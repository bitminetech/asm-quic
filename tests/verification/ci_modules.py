"""Build only the reviewed import graph, in a fresh directory with no Lake cache."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

# These sources are checked out separately from the proposed change.
MODELS = {
    "Arm64": ("arm64", "b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b", "arm64-semantics"),
    "X86": ("x86lean", "2a32a6ec0b5ddfe625f3720ac647082830390917", "."),
    "Sail": ("lean-sail", "079463134b9c50450b8393e1566a09fc492a34d9", "."),
    "LeanRV64D": ("sail-riscv-lean", "51c635c460125ac87955d061fcd902ce03b8011f", "."),
}
BINARIES = {
    "lean": "3e0d0d3d801675359f2d4cf9815bfdb417b20b92fdd9d48b3b14c95bbae28bbf",
    "leanchecker": "1f389d542a5107452022674e0006ad8bca843584e2229e6a14793117788bbee3",
    "llvm-objdump": "7952ce3fa0f4648cf9abc75e0f587b294eaf7faf89b587ff862f789deda6a045",
    "llvm-nm": "0c2a6f91bacf5453425ab10b734f25bb06414ab14a5d4b476c577daf544843a6",
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(test, reason):
    if not test:
        raise ValueError(reason)


class Replay:
    def __init__(self, work, reviewed, current, imports, lean):
        self.out = work / "oleans"
        self.out.mkdir()
        self.reviewed = reviewed
        self.current = current
        self.imports = imports
        self.roots = {"EthLib": reviewed / "lean/Imports/ethlib"}
        self.bin = lean
        for name in ("lean", "leanchecker"):
            require(digest(lean / name) == BINARIES[name], f"unrecognized {name}")
        self.sources = {}
        self.run("lean", "--version")

    def run(self, tool, *args):
        env = {"PATH": str(self.bin) + ":/usr/bin:/bin", "LEAN_PATH": str(self.out), "LANG": "C.UTF-8"}
        # The fresh kernel replays large instruction proofs on its main thread.
        # Give it the same stack headroom as the elaborator's worker threads.
        stack = None
        if tool == "leanchecker":
            import resource
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            budget = 512 * 1024 * 1024
            if soft != resource.RLIM_INFINITY and soft < budget:
                stack = soft, hard
                resource.setrlimit(resource.RLIMIT_STACK, (budget if hard == resource.RLIM_INFINITY
                                                           else min(hard, budget), hard))
        try:
            # Fresh replay checks the union of all registered proofs for this ISA.
            timeout = 7200 if tool == "leanchecker" else 2400
            subprocess.run([self.bin / tool, *args], cwd=self.out, env=env, check=True, timeout=timeout)
        finally:
            if stack is not None:
                resource.setrlimit(resource.RLIMIT_STACK, stack)

    def build(self, module, expected=False):
        ns = module.split(".")[0]
        if ns in ("Init", "Lean", "Std"):
            return
        if expected and ns == "Proofs":
            require(module == "Proofs.Baseline", f"candidate code in expected graph: {module}")
        if module in self.sources:
            return
        if ns in MODELS and ns not in self.roots:
            repo, pin, subdir = MODELS[ns]
            path = self.imports / f"{repo}-{pin}"
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
            require(head == pin, f"wrong model revision for {ns}")
            # Compare the Git index, work tree and untracked files to the pin.
            dirty = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=all"], cwd=path)
            require(not dirty, f"modified model checkout {ns}")
            self.roots[ns] = path / subdir
        root = self.roots.get(ns, self.reviewed / "lean")
        rel = Path(*module.split(".")).with_suffix(".lean")
        src = root / rel
        require(src.is_file() and not src.is_symlink(), f"invalid module {src}")
        if ns not in MODELS:
            candidate = self.current / src.relative_to(self.reviewed)
            require(candidate.is_file() and not candidate.is_symlink() and digest(src) == digest(candidate),
                    f"review required for changed {module}")
        for imp in re.findall(r"^(?:(?:public|meta) )*import +([A-Za-z0-9_.]+)", src.read_text(), re.M):
            self.build(imp, expected)
        dest = self.out / rel.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        require(not dest.exists(), f"duplicate module {module}")
        print("Building", module, flush=True)
        # Generating the x86 decoder equation lemmas needs the scoped receiver budget.
        equations = ("Proofs.QuicRecvPNX86ABI", "Proofs.QuicRecvPNX86FetchBounds",
                     "Proofs.QuicTPIntX86_64LeafFlags", "Proofs.QuicTPWriteX86Access")
        opts = ["-DmaxHeartbeats=8000000"] if module in equations else []
        # Match the DER reader replay budget for its large case split.
        limits = ("-j1", "-M11000") if module == "Proofs.QuicDerTakeX86_64" else ("-j2", "-M6000")
        self.run("lean", *limits, "-s400000", *opts, "-R", root, "-o", dest, src)
        self.sources[module] = digest(src)
