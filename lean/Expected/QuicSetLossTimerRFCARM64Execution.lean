import Requirements.QuicSetLossTimerRFC9002
import Expected.QuicSetLossTimerRFCSelection
import Expected.QuicSetLossTimerRFCARM64Amplification
import Expected.QuicSetLossTimerRFCARM64AntiGate
import Expected.QuicSetLossTimerRFCARM64LossScan
import Expected.QuicSetLossTimerRFCARM64LossGate
import Expected.QuicSetLossTimerRFCARM64ProbeScanSchedule
import Expected.QuicSetLossTimerRFCARM64Finish

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event)
open Quic.PTOPeriod (apart extent connectionSize)
open Quic.PTOPeriod.ARM64 (addr ptr)

def lossWrites (s : State) : List (Word × Word) :=
  initialSpaceWords s ++ stackWords s 1 ++ stackWords s 2

structure TimerExecutionEntry (base : Word) (s : State) extends LossScanEntry base s where
  periodImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) s.mem
  periodSeparate : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (frame s) 80
  connExtent : extent (ptr s 0) connectionSize
  inputExtent : extent (frame s + 48) 8
  outputExtent : extent (frame s + 56) 8
  clockSeparate : apart (ptr s 1) 8 (frame s) 80
  timerCodeSeparate : apart base (4 * words.length) (ptr s 0 + lossTimerOffset) 8
  timerWritable : s.mem.canWrite (ptr s 0 + lossTimerOffset) 8 = true
  readClock : s.mem.canRead (ptr s 1) 8 = true
  frameReadable : ∀ i : Fin 9, s.mem.canRead (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  additionalReadable : ∀ a ∈ readSlots (ptr s 0), s.mem.canRead a 8 = true
theorem TimerExecutionEntry.connReadable {base : Word} {s : State}
    (e : TimerExecutionEntry base s) (a : Word) (h : a ∈ connectionReadSlots (ptr s 0)) :
    s.mem.canRead a 8 = true :=
  e.additionalReadable a (List.mem_append_left _ h)

def FinishExecutionExpected : Prop :=
  ∀ base s u, TimerExecutionEntry base s →
    ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem →
    u.pc = addr base 107 → u.status = .Running →
    u.sp = frame s → ptr u 19 = ptr s 0 →
    ∃ t, Retired (program base) u (finishTrace base u) t ∧
      t.mem = u.mem.write64 (ptr s 0 + lossTimerOffset) (ptr u 21) ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = 0 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30

def ResetScanExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 40 →
    ∃ t, Retired (program base) s [(addr base 40, [], [])] t ∧
      t.pc = addr base 41 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ptr t 20 = 0 ∧ ∀ reg : BitVec 5, reg ≠ 20#5 → ptr t reg = ptr s reg

def AntiCallExecutionExpected : Prop :=
  ∀ base s u, TimerExecutionEntry base s →
    ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem →
    u.pc = addr base 91 → u.status = .Running →
    u.sp = frame s → ptr u 19 = ptr s 0 → ptr u 0 = ptr s 0 → ptr u 1 = 0 →
    let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
    let input : Quic.PTOPeriodUncapped.PublicWords := ⟨0, r.smooth, r.variance, r.delay, r.backoff⟩
    ∃ t, LinkedFetched base u
      (publicProbeCompute .antiDeadlock base (frame s) (ptr s 0) (ptr s 1) r.now input ++
        [(addr base 106, [], [])]) t ∧
      t.pc = addr base 107 ∧ t.status = .Running ∧ t.sp = frame s ∧ ptr t 19 = ptr s 0 ∧
      ptr t 21 = probeDeadline r .initial r.now ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) t.mem

def TimerExecutionExpected : Prop :=
  ∀ base s, TimerExecutionEntry base s →
    let inputs := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
    ∃ trace m t, LinkedFetched base s trace t ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m ∧
      t.mem = m.write64 (ptr s 0 + lossTimerOffset) (choose inputs) ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference inputs).1 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30

def publicLossGate (base conn minimum : Word) : List Event :=
  [(addr base 21, [], []), (addr base 22, [], [])] ++
    if minimum ≠ unset then []
    else [(addr base 23, [(conn + stateOffset, 8)], []), (addr base 24, [], []),
          (addr base 25, [], [])]

def publicPeerGate (base conn : Word) (i : Inputs) : List Event :=
  [(addr base 81, [(conn + roleOffset, 8)], []), (addr base 82, [], [])] ++
    (if i.recovery.role ≠ 0 then [] else
      [(addr base 83, [(conn + flagsOffset, 8)], []), (addr base 84, [], []), (addr base 85, [], [])]) ++
    if i.recovery.role = 0 ∧ i.recovery.confirmed = false then
      [(addr base 86, [(Quic.SetLossTimer.spaceBase conn .handshake + handshakeAckOffset, 8)], []),
       (addr base 87, [], []), (addr base 88, [], [])]
    else []

def publicAntiGate (base conn : Word) (i : Inputs) : List Event :=
  [(addr base 79, [(Quic.SetLossTimer.spaceBase conn .application + spaceFlightOffset, 8)], []),
   (addr base 80, [], [])] ++
    if (i.recovery.space .application).inFlight = 0 then publicPeerGate base conn i else []

def publicAntiPart (base sp conn clock : Word) (i : Inputs) : List Event :=
  let r := i.recovery
  publicAntiGate base conn i ++
    if (r.space .application).inFlight = 0 ∧ ¬peerCompletedValidation i then
      [(addr base 89, [], []), (addr base 90, [], [])] ++
      publicProbeCompute .antiDeadlock base sp conn clock r.now ⟨0, r.smooth, r.variance, r.delay, r.backoff⟩ ++
      [(addr base 106, [], [])]
    else []

def publicProbePart (base sp conn clock : Word) (i : Inputs) : List Event :=
  let r := i.recovery
  [(addr base 40, [], [])] ++
    (publicProbeSpace base sp conn r.flags r .initial ++
     publicProbeSpace base sp conn r.flags r .handshake ++
     publicProbeSpace base sp conn r.flags r .application) ++
    [(addr base 77, [], []), (addr base 78, [], [])] ++
    if probeMinimum r = unset then publicAntiPart base sp conn clock i else []

def beforeCommit (base : Word) (s : State) : List Event :=
  let conn := ptr s 0
  let clock := ptr s 1
  let i := inputsAt s.mem.read64 conn clock
  let r := i.recovery
  let minimum := lossMinimum r
  lossScanTrace base s ++ publicLossGate base conn minimum ++
    if minimum ≠ unset ∨ 3 ≤ r.state.toNat then []
    else amplificationTrace base conn r.role r.flags ++
      if amplificationBlocked i then [] else publicProbePart base (frame s) conn clock i

def commitTail (base : Word) (s : State) : List Event :=
  let stack := frame s
  [(addr base 107, [], [(ptr s 0 + lossTimerOffset, 8)]), (addr base 108, [], []),
   (addr base 109, [(stack + 32, 16)], []), (addr base 110, [(stack + 16, 16)], []),
   (addr base 111, [(stack, 16)], []), (addr base 112, [], [])]

def TimerScheduleExpected : Prop :=
  ∀ base s, TimerExecutionEntry base s →
    let inputs := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
    ∃ m t, LinkedFetched base s (beforeCommit base s ++ commitTail base s) t ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m ∧
      t.mem = m.write64 (ptr s 0 + lossTimerOffset) (choose inputs) ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference inputs).1 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30

end Quic.SetLossTimer.RFC9002.ARM64
