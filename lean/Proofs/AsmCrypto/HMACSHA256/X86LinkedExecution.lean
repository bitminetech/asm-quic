import Proofs.AsmCrypto.HMACSHA256.X86Code
import Proofs.AsmCrypto.HMACSHA256.LinkedExecution

namespace Crypto.HMACSHA256

namespace X86_64

def stepLoaded (routine : Routine) (base : Address) (s : X86.Cpu) : Option X86.Cpu := do
  guard (!s.stopped && X86.canonical s.rip)
  let ins ← routine.fetch (decodeAt routine) X86.Instr.len base s.rip s.mem.read
  return X86.step ins s

theorem step_at (routine : Routine) (base : Address) (s : X86.Cpu) (off : Nat)
    (ins : X86.Instr) (loaded : routine.Loaded base s.mem.read)
    (pc : s.rip = base + BitVec.ofNat 64 off) (addressable : off < 2 ^ 64)
    (decoded : decodeAt routine off = some ins) (positive : 0 < ins.len)
    (within : off + ins.len ≤ routine.image.size) (live : s.ms = none)
    (validAddress : X86.canonical s.rip = true) :
    stepLoaded routine base s = some (X86.step ins s) := by
  have fetched := routine.fetch_at _ _ _ _ _ _ _ loaded pc addressable decoded positive within
  simp [stepLoaded, guard, X86.Cpu.stopped, live, validAddress, fetched]

end X86_64

end Crypto.HMACSHA256
