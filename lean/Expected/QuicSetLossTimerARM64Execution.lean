import Expected.QuicSetLossTimerARM64LossScan
import Expected.QuicSetLossTimerARM64LossGate
import Expected.QuicSetLossTimerARM64AntiFinish

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (apart extent connectionSize)
open Quic.PTOPeriod.ARM64 (addr ptr)

def lossWrites (s : State) : List (Word × Word) :=
  initialSpaceWords s ++ stackWords s 1 ++ stackWords s 2

structure TimerExecutionEntry (base : Word) (s : State) extends LossScanEntry base s where
  periodImage : Quic.PTOPeriod.ARM64.HasImage (ptoBase base) s.mem
  periodSeparate : apart (ptoBase base) (4 * Quic.PTOPeriod.ARM64.words.length) (frame s) 80
  connExtent : extent (ptr s 0) connectionSize
  inputExtent : extent (frame s + 48) 8
  outputExtent : extent (frame s + 56) 8
  clockSeparate : apart (ptr s 1) 8 (frame s) 80
  timerCodeSeparate : apart base (4 * words.length) (ptr s 0 + lossTimerOffset) 8
  timerWritable : s.mem.canWrite (ptr s 0 + lossTimerOffset) 8 = true
  readClock : s.mem.canRead (ptr s 1) 8 = true
  frameReadable : ∀ i : Fin 9, s.mem.canRead (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  connReadable : ∀ a ∈ connectionReadSlots (ptr s 0), s.mem.canRead a 8 = true

def TimerExecutionExpected : Prop :=
  ∀ base s, TimerExecutionEntry base s →
    let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
    ∃ trace m t, LinkedFetched base s trace t ∧ trace.length ≤ 346 ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m ∧
      t.mem = m.write64 (ptr s 0 + lossTimerOffset) (choose r) ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference r).1 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30

end Quic.SetLossTimer.ARM64
