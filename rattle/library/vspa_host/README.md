# vspa_host

How a program on the VSPA2 gets its input from another processor, and answers.

- **A message is one array, received and answered in place.** `message::receive` fills an uninitialised `[u32; N]`, and `message::complete` sends it back with a number, a status and a value. Those three aren't in the array, so the program can't read them.
- **The contracts say only what the two system calls carry.** That they copy nothing on the chip, and that the answer's number is stored last, is for the backend to prove.
- **On x86_64 no program that uses this has a verdict,** since Linux has no such calls. So it is a crate of its own, and not part of `os`.
