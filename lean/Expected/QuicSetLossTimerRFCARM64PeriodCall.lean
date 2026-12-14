import Expected.QuicSetLossTimerRFCARM64

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)

inductive ProbeCall where | inFlight | antiDeadlock

def ProbeCall.first : ProbeCall → Nat
  | .inFlight => 58
  | .antiDeadlock => 91

def ProbeCall.resume (path : ProbeCall) : Nat := path.first + 4

structure PeriodCallEntry (path : ProbeCall) (base : Word) (s : State) : Prop where
  timerImage : HasImage base s.mem
  periodImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) s.mem
  pc : s.pc = addr base path.first
  running : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (addr base path.resume).toNat % 4 = 0
  connExtent : Quic.PTOPeriod.extent (ptr s 0) Quic.PTOPeriod.connectionSize
  inputExtent : Quic.PTOPeriod.extent (s.sp + 48) 8
  outputExtent : Quic.PTOPeriod.extent (s.sp + 56) 8
  connInput : apart (ptr s 0) Quic.PTOPeriod.connectionSize (s.sp + 48) 8
  connOutput : apart (ptr s 0) Quic.PTOPeriod.connectionSize (s.sp + 56) 8
  inputOutput : apart (s.sp + 48) 8 (s.sp + 56) 8
  inputTimerCode : apart base (4 * words.length) (s.sp + 48) 8
  inputPeriodCode : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (s.sp + 48) 8
  outputPeriodCode : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (s.sp + 56) 8
  inputWritable : s.mem.canWrite (s.sp + 48) 8 = true
  outputWritable : s.mem.canWrite (s.sp + 56) 8 = true
  inputReadable : s.mem.canRead (s.sp + 48) 8 = true
  varianceReadable : s.mem.canRead (ptr s 0 + Quic.PTOPeriod.varianceOffset) 8 = true
  smoothReadable : s.mem.canRead (ptr s 0 + Quic.PTOPeriod.smoothOffset) 8 = true
  delayReadable : s.mem.canRead (ptr s 0 + Quic.PTOPeriod.delayOffset) 8 = true
  countReadable : s.mem.canRead (ptr s 0 + Quic.PTOPeriod.countOffset) 8 = true

def periodCallTrace (path : ProbeCall) (base : Word) (s : State) : List Event :=
  [(addr base path.first, [], [(s.sp + 48, 8)]),
   (addr base (path.first + 1), [], []), (addr base (path.first + 2), [], []),
   (addr base (path.first + 3), [], [])]

def periodInputs (s : State) : Quic.PTOPeriodUncapped.PublicWords :=
  ⟨ptr s 1, s.mem.read64 (ptr s 0 + Quic.PTOPeriod.smoothOffset),
    s.mem.read64 (ptr s 0 + Quic.PTOPeriod.varianceOffset),
    s.mem.read64 (ptr s 0 + Quic.PTOPeriod.delayOffset),
    s.mem.read64 (ptr s 0 + Quic.PTOPeriod.countOffset)⟩

def periodCallMemory (s : State) : Memory :=
  let m := s.mem.write64 (s.sp + 48) (ptr s 1)
  match (Quic.PTOPeriodUncapped.result (periodInputs s)).2 with
  | none => m
  | some period => m.write64 (s.sp + 56) period

def PeriodCallExpected : Prop :=
  ∀ path base s, PeriodCallEntry path base s →
    ∃ start ret,
      Retired (program base) s (periodCallTrace path base s) start ∧
      Quic.PTOPeriodUncapped.ARM64.inputs start = periodInputs s ∧
      PeriodRun base start
        (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) start) ret ∧
      ret.pc = addr base path.resume ∧ ret.status = .Running ∧ ret.sp = s.sp ∧
      ret.mem = periodCallMemory s ∧ ptr ret 0 = (Quic.PTOPeriodUncapped.result (periodInputs s)).1 ∧
      (∀ i : BitVec 5, 7 ≤ i.toNat → i ≠ 30 → ptr ret i = ptr s i) ∧
      (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) start).length ≤ 29

end Quic.SetLossTimer.RFC9002.ARM64
