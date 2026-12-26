# Sourced by the scripts that apply a theorem to a verdict. They read what Bazel has built in a tree, for as long as they run, and a build of another run there may change it under them.
# So one run at a time has the tree: `lock_tree FOLDER` waits for the others, and the lock goes when the script ends. A program that stays behind must not get it: `9>&-`, for Bazel's server.
# Whoever writes into such a tree takes the same lock: `flock FOLDER rsync ...`.
lock_tree() {
  exec 9< "$1"
  flock -n 9 || { echo "waiting for another run in $1" >&2; flock 9; }
}
