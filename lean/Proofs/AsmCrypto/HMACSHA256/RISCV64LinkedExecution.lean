import Proofs.AsmCrypto.HMACSHA256.RISCV64Code
import Proofs.AsmCrypto.HMACSHA256.LinkedExecution

namespace Crypto.HMACSHA256

namespace RISCV64

open Crypto.RISCV64

def Op.accessesOK (op : Op) (s : CPU) : Bool :=
  let allowed : Access → Bool
    | .fetch p width => s.mem.canExec p width
    | .read p width => p.toNat % width.bytes == 0 && s.mem.canRead p width.bytes
    | .write p width => p.toNat % width.bytes == 0 && s.mem.canWrite p width.bytes
  match op with
  | .scalar i => (i.op.accesses s).all allowed
  | _ => true

def stepLoaded (routine : Routine) (base : Address) (s : CPU) : Option CPU := do
  let op ← routine.fetch (decodeAt routine) Op.width base s.pc s.mem.read8
  guard (s.pc.toNat % 2 == 0 && s.mem.canExec s.pc op.width && op.accessesOK s)
  return op.step s

theorem step_at (routine : Routine) (base : Address) (s : CPU) (off : Nat)
    (op : Op) (loaded : routine.Loaded base s.mem.read8)
    (pc : s.pc = base + BitVec.ofNat 64 off) (addressable : off < 2 ^ 64)
    (decoded : decodeAt routine off = some op) (positive : 0 < op.width)
    (within : off + op.width ≤ routine.image.size) (aligned : s.pc.toNat % 2 = 0)
    (executable : s.mem.canExec s.pc op.width = true) (allowed : op.accessesOK s = true) :
    stepLoaded routine base s = some (op.step s) := by
  have fetched := routine.fetch_at _ _ _ _ _ _ _ loaded pc addressable decoded positive within
  simp [stepLoaded, guard, aligned, executable, allowed, fetched]

end RISCV64

end Crypto.HMACSHA256
