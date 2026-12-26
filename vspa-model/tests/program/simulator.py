"""The simulator that the tests run images on: ../../fastsim, or the module that VSPA_SIM names (a path to a .py file).

Such a module has a class `Model` with
  load_elf(path) -> (entry, {symbol: byte address})    boot(entry)    cycles()
  run(n)         at most n steps; 0 if the program goes on or sleeps, anything else if it stopped with an error, and then
  terminal       is a list whose last element says why
  read_words(byte address, count), write_words(byte address, words)     32-bit words of the data memory
  write_reg(2, 1)     the go of the other processor
and, if it can't run every program, an exception `Unsupported`. A test that meets it ends with status 77 and says so: it was skipped, not passed.
If run(1) can go on for more than one step, the module says STEPS_EXACTLY = False; then nobody looks at what memory holds in the moment of the answer.

What a test prints ends with the simulator's name, as in [on fastsim].
"""
import importlib.util
import os
import pathlib
import sys

FASTSIM = pathlib.Path(__file__).resolve().parents[2] / "fastsim" / "fastsim.py"
SKIPPED = 77


def load():
    path = pathlib.Path(os.environ.get("VSPA_SIM") or FASTSIM).resolve()
    if not path.is_file():
        skip(f"there is no simulator: {path} does not exist (VSPA_SIM names another one)")
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[path.stem] = module
    spec.loader.exec_module(module)
    return path.stem, module


def on():
    """For the last line of a test whose runs are processes of their own."""
    return f"[on {pathlib.Path(os.environ.get('VSPA_SIM') or FASTSIM).stem}]"


def skip(why):
    print(f"skipped: {why}")
    sys.exit(SKIPPED)


def pass_on(run):
    """For a test that starts itself again: a run that was skipped ends the test as skipped."""
    if run.returncode == SKIPPED:
        print(((run.stdout or "") + (run.stderr or "")).strip())
        sys.exit(SKIPPED)


class Named:
    """A stream whose lines end with the simulator's name."""

    def __init__(self, stream):
        self._stream, self._text = stream, False

    def write(self, text):
        for part in text.splitlines(keepends=True):
            line = part.rstrip("\n")
            self._text |= bool(line)
            end = f" {on()}" if self._text and part.endswith("\n") else ""
            self._stream.write(line + end + part[len(line):])
            self._text &= not part.endswith("\n")
        return len(text)

    def __getattr__(self, name):
        return getattr(self._stream, name)


class Model:
    """The module's `Model`; what it does not support ends the test as skipped."""

    def __init__(self):
        if not isinstance(sys.stdout, Named):
            sys.stdout, sys.stderr = Named(sys.stdout), Named(sys.stderr)
        name, module = load()
        self.steps_exactly = getattr(module, "STEPS_EXACTLY", True)
        unsupported = getattr(module, "Unsupported", ())

        def guarded(f):
            def call(*args):
                try:
                    return f(*args)
                except unsupported as e:
                    skip(f"not in {name}: {e}")
            return call

        self._model = guarded(module.Model)()
        self._guarded = guarded

    def __getattr__(self, name):
        value = getattr(self._model, name)
        return self._guarded(value) if callable(value) else value
