import Proofs.QuicOnLossTimerARM64CountStore
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {c : Children State} {spacePack : SpaceLog → c.Log}
  {periodPack : PeriodEvents → c.Log} {pack : UnackedEvents → c.Log} {r : SentRing}

def rewindPath (pack : UnackedEvents → c.Log) (a : Invocation os) (q : Space)
    (es : UnackedEvents) :=
  if q = .application then [] else unackedPath (c := c) pack a q es

def RewindTrace (a : Invocation os) (q : Space) (r : SentRing) (es : UnackedEvents) :=
  if q = .application then es = [] else UnackedEventsFor a q r es

theorem RewindTrace.unique {es fs} (h : RewindTrace a q r es)
    (k : RewindTrace a q r fs) : es = fs := by
  unfold RewindTrace at h k
  split at h <;> rename_i cond
  · rw [if_pos cond] at k;exact h.trans k.symm
  · rw [if_neg cond] at k;exact h.unique k

theorem doRewind (e : Loaded load a) (z : UnackedEnv a) (links : SupportsUnacked a c pack)
    (input : q ≠ .application → SentInput a.b (original a) q r)
    (h : Pending a q (if q = .application then 468 else 436)
      (posted a.b (original a) q) s) :
    ∃ es t, RewindTrace a q r es ∧ Walk a c (rewindPath (c := c) pack a q es) s t ∧
      Updated a t 468 (rewound a.b (original a) q r) := by
  by_cases app : q = .application
  · rw [if_pos app] at h
    refine ⟨[],s,?_,?_,?_⟩
    · rw [RewindTrace,if_pos app]
    · rw [rewindPath,if_pos app]
      exact .block (.nil _) (by simp)
    · rw [rewound,if_pos app];exact h.current
  · rw [if_neg app] at h
    obtain ⟨es,t,facts,path,done⟩ := callUnacked e z links (input app) app h
    refine ⟨es,t,?_,?_,done⟩
    · rw [RewindTrace,if_neg app];exact facts
    · rw [rewindPath,if_neg app];exact path

def probeSpace (a : Invocation os) (best : Option Space) :=
  best.getD (antiDeadlock (handshakeFlags a))

def finishLog (spacePack : SpaceLog → c.Log) (pack : UnackedEvents → c.Log)
    (a : Invocation os) (best : Option Space) (es : UnackedEvents) :=
  let q := probeSpace a best
  ((selectedPath (c := c) spacePack a best ++ (postLog a.b q).map Observation.step) ++
    rewindPath (c := c) pack a q es) ++ (countLog a).map Observation.step

theorem finishProbe (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c spacePack)
    (z : UnackedEnv a) (raw : SupportsUnacked a c pack)
    (input : probeSpace a best ≠ .application → SentInput a.b (original a) (probeSpace a best) r)
    {f : Space → Address} (prior : ProbeScan a f s 320 3 best) :
    ∃ es t, RewindTrace a (probeSpace a best) r es ∧
      Walk a c (finishLog (c := c) spacePack pack a best es) s t ∧
      Updated a t 484 (probed a.b (original a) (probeSpace a best) r) := by
  obtain ⟨u,path,ready,ptr,idx⟩ := selectedSpace e env links prior
  obtain ⟨v,run,bounds,pending⟩ := post (q := probeSpace a best) e ready ptr idx
  obtain ⟨es,w,facts,logged,after⟩ := doRewind e z raw input pending
  obtain ⟨t,done,scope,result⟩ := advanceCount e after
  exact ⟨es,t,facts,((path.append (tracked run bounds)).append logged).append (tracked done scope),result⟩

def chosenProbe (a : Invocation os) := probeSpace a (earliest (schedule a))

def fullProbeLog (spacePack : SpaceLog → c.Log) (periodPack : PeriodEvents → c.Log)
    (pack : UnackedEvents → c.Log) (a : Invocation os) (ei eh ea : PeriodEvents)
    (es : UnackedEvents) :=
  probeScanLog (c := c) spacePack periodPack a (schedule a) ei eh ea ++
    finishLog (c := c) spacePack pack a (earliest (schedule a)) es

theorem completeScan (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c spacePack)
    (z : UnackedEnv a) (raw : SupportsUnacked a c pack)
    {f : Space → Address} {u : State} {log : List (Observation c.Log)}
    (input : probeSpace a best ≠ .application → SentInput a.b (original a) (probeSpace a best) r)
    (scan : Walk a c log s u) (ready : ProbeScan a f u 320 3 best) :
    ∃ es t, RewindTrace a (probeSpace a best) r es ∧
      Walk a c (log ++ finishLog (c := c) spacePack pack a best es) s t ∧
      Updated a t 484 (probed a.b (original a) (probeSpace a best) r) := by
  obtain ⟨es,t,te,tail,result⟩ := finishProbe e env links z raw input ready
  exact ⟨es,t,te,scan.append tail,result⟩

theorem joinProbe {f : Space → Address} (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c spacePack)
    (z : UnackedEnv a) (raw : SupportsUnacked a c pack)
    (input : probeSpace a best ≠ .application → SentInput a.b (original a) (probeSpace a best) r)
    (P : Space → PeriodEvents → Prop)
    (head : PeriodEvents → PeriodEvents → PeriodEvents → List (Observation c.Log))
    (initialPath : ∃ ei eh ea u, P .initial ei ∧ P .handshake eh ∧
      P .application ea ∧
      Walk a c (head ei eh ea) s u ∧
      ProbeScan a f u 320 3 best) :
    ∃ ei eh ea es t, P .initial ei ∧ P .handshake eh ∧
      P .application ea ∧ RewindTrace a (probeSpace a best) r es ∧
      Walk a c (head ei eh ea ++
        finishLog (c := c) spacePack pack a best es) s t ∧
      Updated a t 484 (probed a.b (original a) (probeSpace a best) r) := by
  obtain ⟨ei,eh,ea,u,ti,th,ta,scan,ready⟩ := initialPath
  obtain ⟨es,t,te,path,result⟩ := completeScan (log := head ei eh ea) (best := best) (f := f)
    (r := r) e env links z raw input scan ready
  exact ⟨ei,eh,ea,es,t,ti,th,ta,te,path,result⟩

theorem fullProbeWith {f : Space → Address} (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c spacePack)
    (period : PeriodEnv a) (pto : SupportsPeriod a c periodPack)
    (z : UnackedEnv a) (raw : SupportsUnacked a c pack)
    (input : probeSpace a (earliest f) ≠ .application → SentInput a.b (original a) (probeSpace a (earliest f)) r)
    (eq : ∀ q, f q = if excluded a q then unset
      else SetLossTimer.deadline (sentAt a q) (probeDuration a q).toNat)
    (prior : Scan a s 160 3 none) :
    ∃ ei eh ea es t, ProbeTrace a .initial ei ∧ ProbeTrace a .handshake eh ∧
      ProbeTrace a .application ea ∧ RewindTrace a (probeSpace a (earliest f)) r es ∧
      Walk a c (probeScanLog (c := c) spacePack periodPack a f ei eh ea ++
        finishLog (c := c) spacePack pack a (earliest f) es) s t ∧
      Updated a t 484 (probed a.b (original a) (probeSpace a (earliest f)) r) :=
  joinProbe (best := earliest f) (f := f) (r := r) e env links z raw input
    (ProbeTrace a) (probeScanLog (c := c) spacePack periodPack a f)
    (probeScanWith (f := f) e env period links pto eq prior)

theorem fullProbe (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c spacePack)
    (period : PeriodEnv a) (pto : SupportsPeriod a c periodPack)
    (z : UnackedEnv a) (raw : SupportsUnacked a c pack)
    (input : chosenProbe a ≠ .application → SentInput a.b (original a) (chosenProbe a) r)
    (prior : Scan a s 160 3 none) :
    ∃ ei eh ea es t, ProbeTrace a .initial ei ∧ ProbeTrace a .handshake eh ∧
      ProbeTrace a .application ea ∧ RewindTrace a (chosenProbe a) r es ∧
      Walk a c (fullProbeLog (c := c) spacePack periodPack pack a ei eh ea es) s t ∧
      Updated a t 484 (probed a.b (original a) (chosenProbe a) r) :=
  fullProbeWith (f := schedule a) (r := r) e env links period pto z raw input (probeValue a) prior

end Quic.OnLossTimer.ARM64
