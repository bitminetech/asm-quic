import Arm64.Trusted.ISA.Semantics

namespace Quic.FrameAck.ARM64Delay

open Arm64

abbrev Word := BitVec 64
abbrev reg (s : State) (n : BitVec 5) := s.readReg64 (.gpr n)

/-- Four register instructions at byte 164 of the linked ACK parser. -/
def words : List (BitVec 32) := [0x9aca212b, 0x9aca256c, 0xeb09019f, 0xda9f0169]

def program (pc : Word) : Program := Program.ofWords pc words

structure Image (pc : Word) (m : Memory) : Prop where
  atWord : ∀ i : Fin words.length,
    let addr := pc + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ m.canExec addr 4 = true ∧ m.read32 addr = words[i.val]

/-- Register-only instructions are fetched from executable memory at each step. -/
inductive Fetched (p : Program) : Nat → State → State → Prop where
  | done (s : State) : Fetched p 0 s s
  | step {n s u i}
      (running : s.status = .Running)
      (fetch : p.fetchMem s.mem s.pc = some i)
      (tail : Fetched p n (p.evalInst i s) u) : Fetched p (n + 1) s u

end Quic.FrameAck.ARM64Delay
