import Expected.QuicSetLossTimerRFCARM64LossIteration
import Expected.QuicSetLossTimerRFCARM64Eligibility
import Expected.QuicSetLossTimerRFCARM64ProbeCall
import Expected.QuicSetLossTimerRFCARM64ProbeUpdate

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (addr ptr)

def probeSpace (s : State) : Word := ptr s 19 + Quic.Space.Registered.result (ptr s 20)

def probeWord (s : State) : Quic.PTOPeriodUncapped.PublicWords :=
  let conn := ptr s 19
  ⟨ptr s 20, s.mem.read64 (conn + smoothOffset), s.mem.read64 (conn + varianceOffset),
    s.mem.read64 (conn + delayOffset), s.mem.read64 (conn + countOffset)⟩

def probeCanRun (s : State) : Prop :=
  s.mem.read64 (probeSpace s + spaceFlightOffset) ≠ 0#64 ∧
    (ptr s 20 = 2#64 → s.mem.read64 (ptr s 19 + flagsOffset) &&& 8#64 ≠ 0#64)

instance (s : State) : Decidable (probeCanRun s) := by unfold probeCanRun; infer_instance

def probeIterationMemory (s : State) : Memory :=
  if probeCanRun s then
    let m := (lookupMemory s).write64 (s.sp + 48) (ptr s 20)
    match (Quic.PTOPeriodUncapped.result (probeWord s)).2 with
    | none => m
    | some period => m.write64 (s.sp + 56) period
  else lookupMemory s

def probeIterationCandidate (s : State) : Word :=
  if probeCanRun s then
    earlier (deadline (s.mem.read64 (probeSpace s + spaceSentOffset))
      ((Quic.PTOPeriodUncapped.result (probeWord s)).2.getD unset).toNat) (ptr s 21)
  else ptr s 21

structure ProbeIterationEntry (base : Word) (s : State) extends LookupEntry .probe base s where
  periodImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) s.mem
  connExtent : extent (ptr s 19) connectionSize
  inputExtent : extent (s.sp + 48) 8
  outputExtent : extent (s.sp + 56) 8
  connStack : apart (ptr s 19) connectionSize s.sp 80
  outputTimerCode : apart base (4 * words.length) (s.sp + 56) 8
  indexPeriodCode : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (s.sp + 48) 8
  outputPeriodCode : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (s.sp + 56) 8
  outputReadable : s.mem.canRead (s.sp+56) 8 = true
  flightReadable : s.mem.canRead (probeSpace s + spaceFlightOffset) 8 = true
  flagsReadable : s.mem.canRead (ptr s 19 + flagsOffset) 8 = true
  sentReadable : s.mem.canRead (probeSpace s + spaceSentOffset) 8 = true
  inputWordsReadable : ∀ off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    s.mem.canRead (ptr s 19 + off) 8 = true

def ProbeIterationExpected : Prop :=
  ∀ base s, ProbeIterationEntry base s →
    ∃ trace t, LinkedFetched base s trace t ∧ trace.length ≤ 71 ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 41 else 77) ∧
      t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 + 1 ∧
      ptr t 21 = probeIterationCandidate s ∧ t.mem = probeIterationMemory s ∧ ptr t 22 = probeSpace s

end Quic.SetLossTimer.RFC9002.ARM64
