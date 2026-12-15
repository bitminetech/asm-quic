import Reference.QuicSetLossTimerRFC9002
import Expected.QuicSetLossTimerRFCARM64ProbeIteration

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)

def probeState (s : State) (space : Space) : Word := flightDeadline
  (recovery s.mem.read64 (ptr s 19) 0) space

/-- Every memory change in the PTO scan is a write to one of its two
temporary stack words. -/
inductive ProbeScratch (sp : Word) : Memory → Memory → Prop where
  | same (m : Memory) : ProbeScratch sp m m
  | index {m n : Memory} (h : ProbeScratch sp m n) (v : Word) :
      ProbeScratch sp m (n.write64 (sp+48) v)
  | result {m n : Memory} (h : ProbeScratch sp m n) (v : Word) :
      ProbeScratch sp m (n.write64 (sp+56) v)

structure ProbeScanEntry (base : Word) (s : State) extends ProbeIterationEntry base s where
  counter : ptr s 20 = 0
  candidate : ptr s 21 = unset
  spaceFlightRead : ∀ space : Space,
    s.mem.canRead (Quic.SetLossTimer.spaceBase (ptr s 19) space + spaceFlightOffset) 8 = true
  spaceSentRead : ∀ space : Space,
    s.mem.canRead (Quic.SetLossTimer.spaceBase (ptr s 19) space + spaceSentOffset) 8 = true

def ProbeScanExpected : Prop :=
  ∀ base s, ProbeScanEntry base s →
    ∃ trace t, LinkedFetched base s trace t ∧ trace.length ≤ 213 ∧
      t.pc = addr base 77 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = 3 ∧
      ptr t 21 = earlier (probeState s .application)
        (earlier (probeState s .handshake) (probeState s .initial)) ∧
      ProbeScratch s.sp s.mem t.mem ∧
      ptr t 22 = Quic.SetLossTimer.spaceBase (ptr s 19) .application

end Quic.SetLossTimer.RFC9002.ARM64
