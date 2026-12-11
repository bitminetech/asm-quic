import Expected.QuicSetLossTimerARM64

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)

def asEvent (e : Quic.PTOPeriod.Event) : Event := (e.1, e.2.1.toList, e.2.2.toList)

/-- Concatenation of timer instructions and the two linked leaf executions.
Each fragment uses the same architectural state at its entry and exit. -/
inductive LinkedFetched (base : Word) : State → List Event → State → Prop where
  | done (s : State) : LinkedFetched base s [] s
  | timer {s u t : State} {first last : List Event}
      (head : Fetched (program base) s first u) (tail : LinkedFetched base u last t) :
      LinkedFetched base s (first ++ last) t
  | space {s u t : State} {first : List Quic.PTOPeriod.Event} {last : List Event}
      (head : Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program (spaceBase base)) s first u)
      (tail : LinkedFetched base u last t) :
      LinkedFetched base s (first.map asEvent ++ last) t
  | period {s u t : State} {first : List Quic.PTOPeriod.Event} {last : List Event}
      (head : Quic.PTOPeriod.ARM64.Fetched (Quic.PTOPeriod.ARM64.program (ptoBase base)) s first u)
      (tail : LinkedFetched base u last t) :
      LinkedFetched base s (first.map asEvent ++ last) t

def lossAt (s : State) : Word :=
  ptr s 19 + Quic.Space.Registered.result (ptr s 20) + spaceLossOffset

structure LossIterationEntry (base : Word) (s : State) extends LookupEntry .loss base s where
  outputTimerCode : apart base (4 * words.length) (s.sp + 56) 8
  outputReadable : s.mem.canRead (s.sp + 56) 8 = true
  lossReadable : s.mem.canRead (lossAt s) 8 = true
  lossIndexSeparate : apart (lossAt s) 8 (s.sp + 48) 8
  lossOutputSeparate : apart (lossAt s) 8 (s.sp + 56) 8

def LossIterationExpected : Prop :=
  ∀ base s, LossIterationEntry base s →
    ∃ trace t, LinkedFetched base s trace t ∧ trace.length = 20 ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 8 else 21) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = lookupMemory s ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 + 1 ∧
      ptr t 21 = earlier (s.mem.read64 (lossAt s)) (ptr s 21)

end Quic.SetLossTimer.ARM64
