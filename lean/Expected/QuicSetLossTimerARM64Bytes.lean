import Expected.QuicSetLossTimerARM64Execution

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (ptr)

def outsideBytes (base a : Word) (length : Nat) : Prop :=
  ∀ i < length, a ≠ base + BitVec.ofNat 64 i

def TimerBytesExpected : Prop :=
  ∀ base s, TimerExecutionEntry base s →
    ∀ (_lease : BufferLease (ptr s 0) (ptr s 1)),
    let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
    let timer := ptr s 0 + lossTimerOffset
    ∃ trace t, LinkedFetched base s trace t ∧ trace.length ≤ 346 ∧
      t.mem.read64 timer = choose r ∧ t.pc = ptr s 30 ∧ t.sp = s.sp ∧
      t.status = .Running ∧ ptr t 0 = (reference r).1 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 ∧
      (∀ a, outsideBytes (frame s) a 80 → outsideBytes timer a 8 → t.mem.cells a = s.mem.cells a) ∧
      (∀ i < 8, t.mem.cells (ptr s 1 + BitVec.ofNat 64 i) = s.mem.cells (ptr s 1 + BitVec.ofNat 64 i))

end Quic.SetLossTimer.ARM64
