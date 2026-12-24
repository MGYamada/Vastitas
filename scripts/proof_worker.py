"""Share the memory budget of compiler-proof tests across local worktrees."""
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import pwd
import stat
import subprocess


# Keep this text in sync with slotAdvice of cli/Files.lean.
ADVICE = ("proof workers need a private writable .vastitas directory in the account home; "
          "HOME and TMPDIR do not move it")


def lock_directory():
    # Match cli/Files.lean, including worktrees with a different HOME or TMPDIR.
    missing = "cannot find the account home of the compiler-proof worker lock: "
    try:
        home = Path(pwd.getpwuid(os.getuid()).pw_dir)
    except KeyError:
        raise OSError(f"{missing}user ID {os.getuid()} has no account entry; {ADVICE}") from None
    if not home.is_absolute():
        raise OSError(f"{missing}the account entry has no absolute home directory; {ADVICE}")
    return home / ".vastitas"


def open_slot(directory):
    # Keep one inode per user. Unlinking it after release would let another
    # process create a second lock while existing waiters still use the first.
    directory.mkdir(mode=0o700, exist_ok=True)
    parent = os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        info = os.fstat(parent)
        if info.st_uid != os.getuid() or info.st_mode & 0o777 != 0o700:
            raise OSError("invalid compiler-proof worker directory")
        return os.open("proof-slot.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW | os.O_NONBLOCK,
                       0o600, dir_fd=parent)
    finally:
        os.close(parent)


@contextmanager
def proof_slot():
    directory = lock_directory()
    try:
        fd = open_slot(directory)
    except OSError as error:
        # Never fall back to another directory or run without the lock.
        message = (f"cannot open the compiler-proof worker lock {directory / 'proof-slot.lock'}: "
                   f"{error.strerror or error}; {ADVICE}")
        raise (OSError(error.errno, message) if error.errno else OSError(message)) from error
    try:
        info = os.fstat(fd)
        if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid()
                or info.st_nlink != 1 or info.st_mode & 0o077):
            raise OSError("invalid compiler-proof worker lock")
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield fd
    finally:
        os.close(fd)


def run_proof_worker(command, **kwargs):
    env = dict(kwargs.pop("env", os.environ))
    env.setdefault("LEAN_NUM_THREADS", "1")
    with proof_slot() as fd:
        return subprocess.run(command, env=env, pass_fds=(fd,), **kwargs)
