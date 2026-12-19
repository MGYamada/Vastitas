"""Share the memory budget of compiler-proof tests across local worktrees."""
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import pwd
import stat
import subprocess


def lock_directory():
    # Match cli/Files.lean, including worktrees with a different HOME or TMPDIR.
    home = Path(pwd.getpwuid(os.getuid()).pw_dir)
    if not home.is_absolute():
        raise OSError("missing account home for compiler-proof worker")
    return home / ".vastitas"


@contextmanager
def proof_slot():
    # Keep one inode per user. Unlinking it after release would let another
    # process create a second lock while existing waiters still use the first.
    directory = lock_directory()
    directory.mkdir(mode=0o700, exist_ok=True)
    parent = os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        info = os.fstat(parent)
        if info.st_uid != os.getuid() or info.st_mode & 0o777 != 0o700:
            raise OSError("invalid compiler-proof worker directory")
        fd = os.open("proof-slot.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW | os.O_NONBLOCK,
                     0o600, dir_fd=parent)
    finally:
        os.close(parent)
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
