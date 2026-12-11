import Expected.QuicSetLossTimerARM64ProbeSchedule
import Expected.QuicSetLossTimerARM64ProbeScan

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def publicProbeSpace (base sp conn flags : Word) (r : Recovery) (space : Space) : List Event :=
  let packet := Quic.SetLossTimer.spaceBase conn space
  let sent := packet + spaceSentOffset
  let fields := r.space space
  let input : Quic.PTOPeriod.PublicWords := ⟨space.id, r.smooth, r.variance, r.delay, r.backoff⟩
  publicLookup .probe base sp ++ stackSpaceTrace base sp ++
    publicEligibility base sp conn packet fields.inFlight space.id flags ++
  if fields.inFlight = 0 ∨ (space = .application ∧ r.confirmed = false) then
    [60,61,62].map fun n => (addr base n, [], [])
  else publicProbeCompute .inFlight base sp conn sent fields.lastSent input ++
    ([58,59,60,61,62].map fun n => (addr base n, [], []))

def publicProbeScan (base : Word) (s : State) : List Event :=
  let conn := ptr s 19
  let flags := s.mem.read64 (conn + flagsOffset)
  let r := recovery s.mem.read64 conn 0
  publicProbeSpace base s.sp conn flags r .initial ++
    publicProbeSpace base s.sp conn flags r .handshake ++
    publicProbeSpace base s.sp conn flags r .application

def ProbeScanScheduleExpected : Prop :=
  ∀ base s, ProbeScanEntry base s →
    ∃ t, LinkedFetched base s (publicProbeScan base s) t ∧ (publicProbeScan base s).length ≤ 213 ∧
      t.pc = addr base 63 ∧ t.status = .Running ∧ t.sp = s.sp ∧ ptr t 19 = ptr s 19 ∧ ptr t 20 = 3 ∧
      ptr t 21 = earlier (probeState s .application)
        (earlier (probeState s .handshake) (probeState s .initial)) ∧ ProbeScratch s.sp s.mem t.mem

end Quic.SetLossTimer.ARM64
