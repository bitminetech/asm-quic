import Expected.QuicIdleResetARM64Suffix
import Expected.QuicPTOPeriodUncappedARM64Equal

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def pathWords (s : State) : List (Word × Word) :=
  if waitWord s = 0 then saveWords s else
    callWords s ++ ((Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2.map
      (fun p => (frameBase s+56, p))).toList

def pathMemory (s : State) : Memory := storeWords s.mem (pathWords s)

def ptoResult (s : State) : Option Word :=
  (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2

def tailTrace (base : Word) (s : State) : List Event :=
  let f := frameBase s
  let i := inputs s
  idleStoreTrace base f (ptr s 0) (ptr s 2) ++
    pingOffsets base f (ptr s 1) i.keepAliveMs i.clockUs ++ finishTrace base f (ptr s 0)

def finalMemory (s : State) : Memory :=
  let i := inputs s
  ((pathMemory s).write64 (ptr s 0+idleOffset) (idleDeadline i))
    |>.write64 (ptr s 0+pingOffset) (pingDeadline i)

def ReadyForTail (base : Word) (s u : State) : Prop :=
  u.pc = addr base 45 ∧ u.status = .Running ∧ u.sp = frameBase s ∧
  u.mem = pathMemory s ∧ ptr u 9 = idleDeadline (inputs s) ∧
  (∀ r : BitVec 5, 12 ≤ r.toNat → r ≠ 29 → r ≠ 30 → ptr u r = ptr s r)

def InitialTrace (base : Word) (s u : State) : Prop :=
  if waitWord s = 0 then
    Fetched (program base) s (saveTrace base s ++ selectionTrace base s ++
      [plain base 21, plain base 44]) u
  else
    ∃ initial returned,
      CallPrepared base s initial ∧
      Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program (ptoBase base)) initial
        (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial) returned ∧
      returned.pc = resume base ∧ frame returned = frame initial ∧
      Fetched (program base) returned
        (activeOffsets base (frameBase s) (ptr s 1) (waitWord s) (inputs s).clockUs (ptoResult s)) u

def Abi (s t : State) : Prop :=
  t.pc = ptr s 30 ∧ t.status = .Running ∧ t.sp = s.sp ∧ ptr t 0 = 0 ∧
  ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 ∧ frame t = frame s ∧
  (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 29 → ptr t r = ptr s r)

def CoreExpected : Prop :=
  ∀ base s, Entry base s → ∃ u t, InitialTrace base s u ∧
    Fetched (program base) u (tailTrace base s) t ∧ t.mem = finalMemory s ∧ Abi s t

end Quic.IdleReset.ARM64
