import Proofs.QuicOnLossTimerRISCV64ProbeChoice
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {f : Space → Address} {c : Children RAMMachine}
    {spacePack : SpaceLog → c.Log} {periodPack : PeriodEvents → c.Log}

def ProbeTrace (a : Invocation) (q : Space) (es : PeriodEvents) : Prop :=
  if excluded a q then es = [] else PeriodEventsFor a q es

def probeBodyLog (spacePack : SpaceLog → c.Log) (a : Invocation) (q : Space) :=
  (lookupLog (c := c) spacePack a .probe (probeSendLog a.b) (probeRecvLog a.b) ++
    (probeStoreLog a.b).map Observation.step) ++ (gateLog a q).map Observation.step

def probeTurnLog (spacePack : SpaceLog → c.Log) (periodPack : PeriodEvents → c.Log)
    (a : Invocation) (f : Space → Address) (q : Space) (best : Option Space) (es : PeriodEvents) :=
  (probeBodyLog (c := c) spacePack a q ++
    (if excluded a q then [] else eligibleLog (c := c) periodPack a f q best es)) ++
    (probeBumpLog a.b).map Observation.step

theorem probeBody (e : Loaded load a) (z : SpaceEnv a) (links : SupportsSpace a c spacePack)
    (scan : ProbeScan a f s 126 q.id best) :
    ∃ t, Walk a c (probeBodyLog (c := c) spacePack a q) s t ∧
      Gate a f q best (if excluded a q then 218 else 170) t := by
  obtain ⟨u,via,found⟩ := probeLookup e z scan.ready scan.lead.index (valid_id q)
  obtain ⟨v,store,stage⟩ := probeStore (q := q) e found (scan.lead.cross found.keeps)
  obtain ⟨w,check,scope,post⟩ := gate e stage
  exact ⟨w,((via.walk e links).append (tracked store (probeStoreScope e))).append (tracked check scope),post⟩

theorem probeTurn (e : Loaded load a) (z : SpaceEnv a) (env : PeriodEnv a)
    (links : SupportsSpace a c spacePack) (pto : SupportsPeriod a c periodPack)
    (eq : f q = if excluded a q then unset
      else SetLossTimer.deadline (sentAt a q) (probeDuration a q).toNat)
    (scan : ProbeScan a f s 126 q.id best) :
    ∃ es t, ProbeTrace a q es ∧
      Walk a c (probeTurnLog (c := c) spacePack periodPack a f q best es) s t ∧
      ProbeScan a f t (if (q.id+1).toNat < (3 : Address).toNat then 126 else 226)
        (q.id+1) (consider f best q) := by
  obtain ⟨u,body,stage⟩ := probeBody (q := q) e z links scan
  by_cases omitSpace : excluded a q
  · rw [if_pos omitSpace] at stage eq
    have start : ProbeScan a f u 218 q.id best := ⟨stage.ready,stage.lead⟩
    obtain ⟨t,go,next⟩ := probeBump e start
    refine ⟨[],t,?_,?_,?_⟩
    · rw [ProbeTrace,if_pos omitSpace]
    · rw [probeTurnLog,if_pos omitSpace,List.append_nil]
      exact body.append (tracked go (probeBumpScope e))
    · rw [skipBest best eq]
      exact next
  · rw [if_neg omitSpace] at stage eq
    obtain ⟨es,v,trace,run,post⟩ := eligible e env pto stage eq.symm
    obtain ⟨t,go,next⟩ := probeBump e post
    refine ⟨es,t,?_,?_,next⟩
    · rw [ProbeTrace,if_neg omitSpace];exact trace
    · rw [probeTurnLog,if_neg omitSpace]
      exact (body.append run).append (tracked go (probeBumpScope e))

def probeScanLog (spacePack : SpaceLog → c.Log) (periodPack : PeriodEvents → c.Log)
    (a : Invocation) (f : Space → Address) (ei eh ea : PeriodEvents) :=
  let first := consider f none .initial
  let second := consider f first .handshake
  (((probeInitLog a.b).map Observation.step ++
      probeTurnLog (c := c) spacePack periodPack a f .initial none ei) ++
    probeTurnLog (c := c) spacePack periodPack a f .handshake first eh) ++
    probeTurnLog (c := c) spacePack periodPack a f .application second ea

set_option maxHeartbeats 500000

theorem combineProbes
    (P : Space → PeriodEvents → Prop)
    (log : Space → Option Space → PeriodEvents → List (Observation c.Log))
    (head : List (Observation c.Log))
    (start : ∃ u, Walk a c head s u ∧ ProbeScan a f u 126 0 none)
    (turn : ∀ q : Space, ∀ v best, ProbeScan a f v 126 q.id best →
      ∃ es t, P q es ∧ Walk a c (log q best es) v t ∧
        ProbeScan a f t (if (q.id+1).toNat < (3 : Address).toNat then 126 else 226)
          (q.id+1) (consider f best q)) :
    let first := consider f none .initial
    let second := consider f first .handshake
    ∃ ei eh ea t, P .initial ei ∧ P .handshake eh ∧ P .application ea ∧
      Walk a c (((head ++ log .initial none ei) ++ log .handshake first eh) ++
        log .application second ea) s t ∧ ProbeScan a f t 226 3 (earliest f) := by
  obtain ⟨u,init,entry⟩ := start
  obtain ⟨ei,v,ti,ri,si⟩ := turn .initial u none entry
  obtain ⟨eh,w,th,rh,sh⟩ := turn .handshake v _ si
  obtain ⟨ea,y,ta,ra,sa⟩ := turn .application w _ sh
  dsimp only
  rw [← scanned]
  exact ⟨ei,eh,ea,y,ti,th,ta,((init.append ri).append rh).append ra,sa⟩

theorem probeScanWith (e : Loaded load a) (z : SpaceEnv a) (env : PeriodEnv a)
    (links : SupportsSpace a c spacePack) (pto : SupportsPeriod a c periodPack)
    (eq : ∀ q, f q = if excluded a q then unset
      else SetLossTimer.deadline (sentAt a q) (probeDuration a q).toNat)
    (r : Scan a s 122 3 none) :
    ∃ ei eh ea t, ProbeTrace a .initial ei ∧ ProbeTrace a .handshake eh ∧
      ProbeTrace a .application ea ∧
      Walk a c (probeScanLog (c := c) spacePack periodPack a f ei eh ea) s t ∧
      ProbeScan a f t 226 3 (earliest f) := by
  obtain ⟨u,init,entry⟩ := probeInit (f := f) e r
  exact combineProbes (a := a) (f := f) (c := c) (ProbeTrace a)
    (probeTurnLog (c := c) spacePack periodPack a f)
    ((probeInitLog a.b).map Observation.step)
    ⟨u,tracked init (probeInitScope e),entry⟩
    (fun q _ _ stage => probeTurn (q := q) e z env links pto (eq q) stage)

theorem probeScan (e : Loaded load a) (z : SpaceEnv a) (env : PeriodEnv a)
    (links : SupportsSpace a c spacePack) (pto : SupportsPeriod a c periodPack)
    (r : Scan a s 122 3 none) :
    ∃ ei eh ea t, ProbeTrace a .initial ei ∧ ProbeTrace a .handshake eh ∧
      ProbeTrace a .application ea ∧
      Walk a c (probeScanLog (c := c) spacePack periodPack a (schedule a) ei eh ea) s t ∧
      ProbeScan a (schedule a) t 226 3 (earliest (schedule a)) :=
  probeScanWith (f := schedule a) e z env links pto (probeValue a) r

end Quic.OnLossTimer.RISCV64
