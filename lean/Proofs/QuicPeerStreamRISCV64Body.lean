import Proofs.QuicStreamFindBounds
import Proofs.QuicPeerStreamRISCV64Missing

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def lookupEvents (a : Invocation) : List Observation :=
  (((argsLog a.b).map Observation.step ++ (issueLog a.b).map Observation.step) ++
    [.lookup (StreamFind.Registered.trace .linuxRV (searchKey a))]) ++ (resultLog a.b).map Observation.step

def searchEvents (a : Invocation) : List Observation :=
  match found a.input with
  | some _ => lookupEvents a
  | none => lookupEvents a ++ missingEvents a

def searchResult (a : Invocation) : Outcome :=
  match found a.input with
  | some slot => ⟨before a.input,0,a.input.layout.base.slot slot.index.toNat⟩
  | none => missing a.input.layout (before a.input) a.input.id.val

theorem lookupBound (a : Invocation) :
    cost (lookupEvents a) ≤ 9*a.input.layout.count + 32 := by
  have bound := StreamFind.path_bound .linuxRV (searchKey a).query (searchKey a).slots
  have fit : (searchKey a).slots.length ≤ a.input.layout.count := by
    change (slots _ _ a.input.members).length ≤ _
    simp only [slots,List.length_map]
    exact lengthBound a.input.input.directory
  simp only [lookupEvents,cost_append,cost_steps,cost_one,Observation.cost,argsLog,issueLog,
    resultLog,List.length_cons,List.length_nil,StreamFind.Registered.trace,List.length_map]
  omega

theorem lookupRoute (c : Looking a s) (r : Returned a s t) :
    Route engine .linuxRV a.b (children a) [.lookup (StreamFind.Registered.trace .linuxRV (searchKey a))] s t := by
  refine .call .lookup c.pc r.run ⟨coverage_checked,r.witness⟩ ?_
  intro u other
  obtain ⟨_,left⟩ := r.run
  change lookupRun a s u at other
  obtain ⟨_,right⟩ := other
  exact (StreamFind.RISCV64.Complete.deterministic left right).2

theorem search_run (e : Loaded load a) (lease : LookupLease a) (grant : CreateLease a)
    (c : Control a (original a) s) (pc : s.regs.get? .PC = some (address (buffers a).entry 54))
    (state : HasWord s 10 (a.b.state)) (req : HasWord s 11 (a.b.request))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) :
    ∃ t, Route engine .linuxRV a.b (children a) (searchEvents a) s t ∧
      cost (searchEvents a) ≤ loopBudget a.input.layout 0 + 9*a.input.layout.count + 68 ∧
      Arrives a t (searchResult a) := by
  obtain ⟨u,p,h,_,pc1,st,head,q,d,id1⟩ := args e c pc state req id
  obtain ⟨v,p2,k⟩ := issue e h pc1 st head q d id1
  obtain ⟨w,r⟩ := k.execute e lease
  obtain ⟨h3,pc3,z,id3,read⟩ := r.restore e k
  obtain ⟨x,p4,h4,_,pc4,z4,id4,value⟩ := result e h3 pc3 z id3 read
  have route : Route engine .linuxRV a.b (children a) (lookupEvents a) s x :=
    .append (.append (.append (.block p (argsLogScope e)) (.block p2 (issueLogScope e)))
      (lookupRoute k r)) (.block p4 (resultLogScope e))
  have bound := lookupBound a
  have choice := lookupResult a.input e.geometry
  change (match found a.input with
    | none => (searchKey a).word = -1
    | some slot => (searchKey a).word = BitVec.ofNat 64 (a.input.layout.base.slot slot.index.toNat) ∧
      (searchKey a).word ≠ -1) at choice
  unfold searchEvents searchResult
  cases pick : found a.input with
  | none =>
    rw [pick] at choice
    change (searchKey a).word = -1 at choice
    rw [if_neg (show ¬ (searchKey a).word ≠ -1 from fun h => h choice)] at pc4
    obtain ⟨t,tail,lim,done⟩ := missing_run e grant h4 pc4 z4 id4
    refine ⟨t,route.append tail,?_,done⟩
    simp only [cost_append]
    omega
  | some slot =>
    rw [pick] at choice
    change (searchKey a).word = BitVec.ofNat 64 (a.input.layout.base.slot slot.index.toNat) ∧
      (searchKey a).word ≠ -1 at choice
    rw [if_pos choice.2] at pc4
    rw [choice.1] at value
    exact ⟨x,route,by dsimp only; omega,original a,⟨h4.epilogue,h4.output,pc4,z4,value⟩,Agree.refl _ _⟩

def enterEvents (a : Invocation) : List Observation :=
  ((pushLog a.b).map Observation.step ++ (connectLog a.b).map Observation.step) ++
    (gateLog a.b).map Observation.step

def bodyEvents (a : Invocation) : List Observation :=
  enterEvents a ++ if 2 ≤ a.input.id.val % 4 then (badStreamLog a.b).map Observation.step
    else searchEvents a

theorem body_run (e : Loaded load a) (lease : LookupLease a) (grant : CreateLease a) :
    ∃ t, Route engine .linuxRV a.b (children a) (bodyEvents a) a.initial t ∧
      cost (bodyEvents a) ≤ loopBudget a.input.layout 0 + 9*a.input.layout.count + 128 ∧
      Arrives a t (expected a.input) := by
  obtain ⟨u,p,h⟩ := push_all e
  obtain ⟨v,r,k,pc,state,req,id⟩ := connect e h
  obtain ⟨w,q,f,_,atW,st,request,query,zero⟩ := gate e k pc state req id
  have start : Route engine .linuxRV a.b (children a) (enterEvents a) a.initial w :=
    .append (.append (.block p (pushLogScope e)) (.block r (connectLogScope e))) (.block q (gateLogScope e))
  have bound : cost (enterEvents a) ≤ 48 := by
    unfold enterEvents
    simp only [cost_append,cost_steps,pushLog,connectLog,gateLog,List.length_cons,List.length_nil]
    decide
  unfold bodyEvents
  rw [referenceSplit]
  by_cases bad : 2 ≤ a.input.id.val % 4
  · rw [if_pos bad] at atW
    rw [if_pos bad,if_pos bad]
    obtain ⟨t,stop,done⟩ := badStream e f.epilogue f.output atW zero
    refine ⟨t,start.append (.block stop (badStreamLogScope e)),?_,original a,done,Agree.refl _ _⟩
    simp only [cost_append,cost_steps,badStreamLog,List.length_cons,List.length_nil]
    omega
  · rw [if_neg bad] at atW
    rw [if_neg bad,if_neg bad]
    obtain ⟨t,tail,lim,done⟩ := search_run e lease grant f atW st request query
    refine ⟨t,start.append tail,?_,?_⟩
    · rw [cost_append]; omega
    · unfold searchResult at done
      cases pick : found a.input <;> rw [pick] at done <;> exact done

end Quic.PeerStream.RISCV64
