import Expected.QuicSetLossTimerARM64AntiGate
import Expected.QuicSetLossTimerARM64ProbeScan
import Expected.QuicSetLossTimerARM64Finish

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (addr ptr)

def savedClockAddress (s : State) : Word := s.mem.read64 (s.sp + 64)

structure AntiFinishEntry (base : Word) (s : State) : Prop where
  timerImage : HasImage base s.mem
  periodImage : Quic.PTOPeriod.ARM64.HasImage (ptoBase base) s.mem
  pc : s.pc = addr base 63
  running : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  connExtent : extent (ptr s 19) connectionSize
  inputExtent : extent (s.sp + 48) 8
  outputExtent : extent (s.sp + 56) 8
  connStack : apart (ptr s 19) connectionSize s.sp 80
  clockStack : apart (savedClockAddress s) 8 s.sp 80
  indexTimerCode : apart base (4 * words.length) (s.sp + 48) 8
  outputTimerCode : apart base (4 * words.length) (s.sp + 56) 8
  indexPeriodCode : apart (ptoBase base) (4 * Quic.PTOPeriod.ARM64.words.length) (s.sp + 48) 8
  outputPeriodCode : apart (ptoBase base) (4 * Quic.PTOPeriod.ARM64.words.length) (s.sp + 56) 8
  indexWritable : s.mem.canWrite (s.sp+48) 8 = true
  outputWritable : s.mem.canWrite (s.sp+56) 8 = true
  indexReadable : s.mem.canRead (s.sp+48) 8 = true
  outputReadable : s.mem.canRead (s.sp+56) 8 = true
  clockSlotReadable : s.mem.canRead (s.sp+64) 8 = true
  clockReadable : s.mem.canRead (savedClockAddress s) 8 = true
  roleReadable : s.mem.canRead (serverAddress s) 8 = true
  flagsReadable : s.mem.canRead (probeFlagsAddress s) 8 = true
  inputWordsReadable : ∀ off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    s.mem.canRead (ptr s 19 + off) 8 = true

def antiCandidate (s : State) : Word :=
  if antiEligible s then
    let r := recovery s.mem.read64 (ptr s 19) (savedClockAddress s)
    probeDeadline r .initial r.now
  else ptr s 21

def AntiFinishExpected : Prop :=
  ∀ base s, AntiFinishEntry base s →
    ∃ trace t, LinkedFetched base s trace t ∧ trace.length ≤ 53 ∧
      t.pc = addr base 88 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 19 = ptr s 19 ∧ ptr t 21 = antiCandidate s ∧ ProbeScratch s.sp s.mem t.mem

end Quic.SetLossTimer.ARM64
