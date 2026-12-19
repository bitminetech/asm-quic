import Proofs.QuicOnLossTimerRISCV64ProbeGate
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

variable {f : Space → Address}

abbrev excluded (a : Invocation) (q : Space) :=
  flight a q = 0 ∨ (q.id = 2 ∧ flags a &&& 8 = 0)

theorem probeValue (a : Invocation) (q : Space) :
    schedule a q = if excluded a q then unset
      else SetLossTimer.deadline (sentAt a q) (probeDuration a q).toNat := by
  have mask (v : Address) : v &&& 8 = 0 ↔ v.getLsbD 3 = false := confirmation_mask v
  rw [probeDuration,period_deadline]
  simp only [schedule,SetLossTimer.RFC9002.flightDeadline,excluded,flight,sentAt,flags,
    SetLossTimer.Recovery.confirmed,id_application,mask]
  split <;> simp_all only [if_pos,if_neg]

def gateLog (a : Invocation) (q : Space) :=
  if flight a q = 0 then flightTestLog a.b q
  else if q.id ≠ 2 then flightTestLog a.b q ++ spaceTestLog a.b
  else (flightTestLog a.b q ++ spaceTestLog a.b) ++ confirmedTestLog a.b

theorem gate (e : Loaded load a) (h : Gate a f q best 144 s) :
    ∃ t, Runs a (gateLog a q) s t ∧ Scoped .linuxRV a.b (gateLog a q) ∧
      Gate a f q best (if excluded a q then 218 else 170) t := by
  obtain ⟨u,one,next⟩ := flightTest e h
  have perm1 := flightTestScope e q
  unfold gateLog excluded
  by_cases empty : flight a q = 0
  · rw [if_pos empty] at next
    rw [if_pos empty,if_pos (Or.inl empty)]
    exact ⟨u,one,perm1,next⟩
  rw [if_neg empty] at next
  rw [if_neg empty]
  obtain ⟨v,two,more⟩ := spaceTest e next
  have perm2 := perm1.append (spaceTestScope e)
  by_cases early : q.id ≠ 2
  · rw [if_pos early] at more
    rw [if_pos early,if_neg (fun bad => bad.elim empty (fun p => early p.1))]
    exact ⟨v,one.append two,perm2,more⟩
  rw [if_neg early] at more
  rw [if_neg early]
  obtain ⟨w,three,last⟩ := confirmedTest e more
  have app : q.id = 2 := Classical.byContradiction early
  simp only [empty,app,false_or,true_and]
  exact ⟨w,(one.append two).append three,perm2.append (confirmedTestScope e),last⟩

variable {c : Children RAMMachine} {pack : PeriodEvents → c.Log}

def eligibleLog (pack : PeriodEvents → c.Log) (a : Invocation)
    (f : Space → Address) (q : Space) (best : Option Space) (es : PeriodEvents) :=
  (periodPath (c := c) pack a q es ++ (deadlineLog a q (probeDuration a q)).map Observation.step) ++
    (pickProbeLog a.b f best q).map Observation.step

theorem eligible (e : Loaded load a) (env : PeriodEnv a) (links : SupportsPeriod a c pack)
    (h : Gate a f q best 170 s)
    (eq : SetLossTimer.deadline (sentAt a q) (probeDuration a q).toNat = f q) :
    ∃ es t, PeriodEventsFor a q es ∧
      Walk a c (eligibleLog (c := c) pack a f q best es) s t ∧
      ProbeScan a f t 218 q.id (consider f best q) := by
  obtain ⟨es,u,trace,path,ret⟩ := callPeriod (q := q) e env links h.ready h.lead.index
  have src : HasWord u 21 (spaceBase a.b.connection q) := ret.keeps.2.2.2.trans h.saved
  obtain ⟨v,run,scope,sum⟩ := finishDeadline (q := q) e ret.ready ret.value src
  have val := sum.value
  rw [eq] at val
  have lead := h.lead.cross (ret.keeps.trans sum.keeps)
  obtain ⟨z,take,perm,post⟩ := compareProbe (q := q) e sum.ready lead val
  exact ⟨es,z,trace,(path.append (tracked run scope)).append (tracked take perm),post⟩

end Quic.OnLossTimer.RISCV64
