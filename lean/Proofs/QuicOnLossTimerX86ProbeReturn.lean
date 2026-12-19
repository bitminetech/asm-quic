import Proofs.QuicOnLossTimerX86TidyWalk
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {r : SentRing} {m : Bytes}
variable {c : Children Cpu} {l : SpaceLog → c.Log} {p : PeriodEvents → c.Log}
variable {u : UnackedEvents → c.Log} {w : TimerEvents → c.Log}

def probeLog (l : SpaceLog → c.Log) (p : PeriodEvents → c.Log) (u : UnackedEvents → c.Log)
    (w : TimerEvents → c.Log) (a : Invocation os) (ei eh ea : PeriodEvents)
    (eu : UnackedEvents) (te : TimerEvents) :=
  fullProbeLog (c := c) l p u a ei eh ea eu ++
    (probeRearmLog (c := c) w a.b te ++ (exitLog a.b).map Observation.step)

theorem endProbe (e : Loaded load a) {v : TimerPlacement a.calls .probe}
    (env : TimerEnv a v) (links : SupportsTimer a c w) (entry : canonical (a.b.child .timer) = true)
    (h : Updated a s 497 m) :
    ∃ es t, TimerEventsFor a .probe m es ∧
      Walk a c (probeRearmLog (c := c) w a.b es ++ (exitLog a.b).map Observation.step) s t ∧
      Done 0 a (rearmed a.b m) t := by
  obtain ⟨es,v,log,path,tail⟩ := probeRearm e env links entry h
  obtain ⟨t,last,done⟩ := tail.finish (c := c) e
  exact ⟨es,t,log,path.append last,done⟩

theorem attachProbe (e : Loaded load a) {v : TimerPlacement a.calls .probe}
    (env : TimerEnv a v) (links : SupportsTimer a c w) (entry : canonical (a.b.child .timer) = true)
    (P : Space → PeriodEvents → Prop) (R : UnackedEvents → Prop)
    (before : PeriodEvents → PeriodEvents → PeriodEvents → UnackedEvents → List (Observation c.Log))
    (prior : ∃ ei eh ea eu j, P .initial ei ∧ P .handshake eh ∧ P .application ea ∧
      R eu ∧ Walk a c (before ei eh ea eu) s j ∧ Updated a j 497 m) :
    ∃ ei eh ea eu te t, P .initial ei ∧ P .handshake eh ∧ P .application ea ∧
      R eu ∧ TimerEventsFor a .probe m te ∧
      Walk a c (before ei eh ea eu ++ (probeRearmLog (c := c) w a.b te ++
        (exitLog a.b).map Observation.step)) s t ∧ Done 0 a (rearmed a.b m) t := by
  obtain ⟨ei,eh,ea,eu,j,fi,fh,fa,rewind,path,ready⟩ := prior
  obtain ⟨te,t,timer,last,done⟩ := endProbe e env links entry ready
  exact ⟨ei,eh,ea,eu,te,t,fi,fh,fa,rewind,timer,path.append last,done⟩

theorem probeReturn (e : Loaded load a) (space : SpaceEnv a) (sl : SupportsSpace a c l)
    (period : PeriodEnv a) (pl : SupportsPeriod a c p)
    (z : UnackedEnv a) (ul : SupportsUnacked a c u)
    {v : TimerPlacement a.calls .probe} (env : TimerEnv a v) (links : SupportsTimer a c w) (entry : canonical (a.b.child .timer) = true)
    (input : chosenProbe a ≠ .application → SentInput a.b (original a) (chosenProbe a) r)
    (h : Scan a s 159 3 none) :
    ∃ ei eh ea eu te t, ProbeTrace a .initial ei ∧ ProbeTrace a .handshake eh ∧
      ProbeTrace a .application ea ∧ RewindTrace a (chosenProbe a) r eu ∧
      TimerEventsFor a .probe (probed a.b (original a) (chosenProbe a) r) te ∧
      Walk a c (probeLog (c := c) l p u w a ei eh ea eu te) s t ∧
      Done 0 a (rearmed a.b (probed a.b (original a) (chosenProbe a) r)) t :=
  attachProbe e env links entry (ProbeTrace a) (RewindTrace a (chosenProbe a) r)
    (fullProbeLog (c := c) l p u a) (fullProbe e space sl period pl z ul input h)

end Quic.OnLossTimer.X86_64
