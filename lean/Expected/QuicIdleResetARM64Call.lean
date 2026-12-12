import Expected.QuicIdleResetARM64Entry

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def waitWord (s : State) : Word := idleWait (inputs s).localUs (inputs s).peerMs

def selectionTrace (base : Word) (s : State) : List Event :=
  (convertOffsets (maxMilliseconds < (inputs s).peerMs.toNat) ++
    chooseOffsets ((inputs s).localUs = 0)).map (plain base)

def callTrace (base : Word) (s : State) : List Event :=
  [plain base 21, plain base 22, (addr base 23, [], [(frameBase s+40, 16)]),
   plain base 24, plain base 25, plain base 26]

def callWords (s : State) : List (Word × Word) :=
  saveWords s ++ [(frameBase s+40, waitWord s), (frameBase s+48, 2)]

def Selected (base : Word) (s t : State) : Prop :=
  Fetched (program base) s (saveTrace base s ++ selectionTrace base s) t ∧
    t.pc = addr base 21 ∧ t.status = .Running ∧ t.sp = frameBase s ∧
    t.mem = storeWords s.mem (saveWords s) ∧
    ptr t 10 = waitWord s ∧ ptr t 0 = ptr s 0 ∧
    ptr t 29 = frameBase s ∧ ptr t 30 = ptr s 30 ∧
    (∀ r : BitVec 5, 12 ≤ r.toNat → r ≠ 29 → ptr t r = ptr s r)

def CallPrepared (base : Word) (s t : State) : Prop :=
  Fetched (program base) s (saveTrace base s ++ selectionTrace base s ++ callTrace base s) t ∧
    Quic.PTOPeriodUncapped.ARM64.Entry (ptoBase base) t ∧
    Quic.PTOPeriodUncapped.ARM64.inputs t = ptoInputs (inputs s) ∧
    t.mem = storeWords s.mem (callWords s) ∧
    ptr t 0 = ptr s 0 ∧ ptr t 1 = frameBase s+48 ∧ ptr t 2 = frameBase s+56 ∧
    t.sp = frameBase s ∧ ptr t 29 = frameBase s ∧ ptr t 30 = resume base ∧
    (∀ r : BitVec 5, 12 ≤ r.toNat → r ≠ 29 → r ≠ 30 → ptr t r = ptr s r)

def CallExpected : Prop :=
  ∀ base s, Entry base s → waitWord s ≠ 0 → ∃ t, CallPrepared base s t

def returnedMemory (s : State) : Memory :=
  let m := storeWords s.mem (callWords s)
  match (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2 with
  | none => m
  | some duration => m.write64 (frameBase s + 56) duration

def ThroughCallExpected : Prop :=
  ∀ base s, Entry base s → waitWord s ≠ 0 →
    ∃ (initial t : State), CallPrepared base s initial ∧
      Quic.PTOPeriodUncapped.ARM64.Fetched
        (Quic.PTOPeriodUncapped.ARM64.program (ptoBase base)) initial
        (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial) t ∧
      t.pc = resume base ∧ t.status = .Running ∧ t.sp = frameBase s ∧
      ptr t 0 = (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).1 ∧
      t.mem = returnedMemory s ∧
      (∀ r : BitVec 5, 12 ≤ r.toNat → r ≠ 29 → r ≠ 30 → ptr t r = ptr s r) ∧
      frame t = frame initial ∧
      (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial).length ≤ 29

end Quic.IdleReset.ARM64
