import Models.QuicV2ARM64

namespace Quic.V2.ARM64
open Arm64

def stagedPointer (s : State) : Word := s.readReg64 (.gpr 4)

structure SecondCallEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 128
  running : s.status = .Running
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]

def secondCallTrace (base : Word) : List Quic.Vget.TraceEvent :=
  [(base + 128, none, none), (base + 132, none, none),
   (base + 136, none, none), (base + 140, none, none)]

def SecondCallExpected : Prop :=
  ∀ (base : Word) (s : State), SecondCallEntry base s →
    ∃ q, Quic.Vget.ARM64.Fetched (program base) s (secondCallTrace base) q ∧
      q.pc = base - 41616 ∧ q.status = .Running ∧ q.mem = s.mem ∧ q.sp = s.sp ∧
      q.readReg64 .lr = base + 144 ∧
      q.readReg64 (.gpr 0) = stagedPointer s ∧
      q.readReg64 (.gpr 1) = stagedPointer s + 8 ∧
      q.readReg64 (.gpr 2) = stagedPointer s + 16 ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 30 →
        q.readReg64 (.gpr r) = s.readReg64 (.gpr r))

end Quic.V2.ARM64
