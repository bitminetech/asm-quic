import Proofs.QuicConnTellLookup
import Proofs.QuicConnTellHandleData
import Proofs.QuicConnTellVisitFrame

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamFree (Arena word)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

theorem lookupWindow (p : Profile) :
    let i := lookupSite p
    let s := (StreamAt.Registered.incoming p)[3]'(by cases p <;> decide)
    (callSite i).entry = StreamAt.Registered.linkedEntry p ∧
    (callSite i).edge.site = StreamAt.Registered.linkedEntry p + BitVec.ofNat 64 s.offset ∧
    sharedOffset p + 24 = s.stackOffset ∧ matchesSpan i 0 (s.call ++ s.continuation) := by
  cases p <;> unfold matchesSpan <;> decide +kernel

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    {m t : Bytes} {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {slots : List (Nat × Address)}

theorem inputFit (p : Profile) : sharedOffset p + 16 + 8 ≤ frame p := by cases p <;> decide
theorem outputFit (p : Profile) : sharedOffset p + 24 + 8 ≤ frame p := by cases p <;> decide

theorem Located.lookupLinked (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b)
    (full : readsImage read b.entry (fetchImage p))
    (can : ∀ v n, inside (b.code p) v n → exec v n) :
    StreamAt.Registered.LinkedCall p (calls (lookupSite p)) read exec (scratchAt p b 24) (b.fp p) := by
  obtain ⟨entry,site,off,matchBytes⟩ := lookupWindow p
  obtain ⟨hit,readBack⟩ := loc.span resolved base g full matchBytes
  simp only [BitVec.ofNat_eq_ofNat,BitVec.sub_zero] at hit readBack
  refine ⟨(resolved _).1.trans entry,_,List.getElem_mem (n := 3) (by cases p <;> decide),
    (resolved _).2.1.trans site,?_,subvalid g.code hit,can _ _ hit,
    fun x hx insideCode => g.separateReads (b.stack p) (by simp [Buffers.exclusive]) _ (by simp)
      x (submem (g.frameRead (outputFit p) (by decide)) hx) (submem hit insideCode),readBack⟩
  rw [scratchAt,cell,off]

theorem Geometry.lookupState (g : Geometry p b) :
    (Region.mk (scratchAt p b 24) 8).Disjoint b.state :=
  fun v out state => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v state
    (submem (g.frameRead (outputFit p) (by decide)) out)

structure LookupData (p : Profile) (b : Buffers) (m : Bytes) (i : Nat) : Prop where
  table : wordAt m (b.arena+928) = word b.layout.table
  index : wordAt m (scratchAt p b 16) = word i
  result : StreamAt.result (word b.layout.table) (word i) = word (b.layout.slot i)
  layout : ∃ r : StreamAt.Layout (word b.layout.table) (word i), r.stateBase = b.arena ∧ r.stateSize = b.extent

theorem Walking.arena (src : Walking b m q c prior xs tx) (g : Geometry p b) :
    Arena b.layout.base b.arena b.extent src.heap.start :=
  ⟨src.pending.bounds,g.aligned _ (by simp),by have := src.heap.containsHeap;omega,g.state⟩

theorem Walking.lookup (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (bank : Installed p b m t ((sharedOffset p+16,word x.index)::slots)) :
    LookupData p b t x.index := by
  have ar := src.arena g
  have ok : x.index < b.layout.base.streams := src.pending.next.1
  exact ⟨(bank.metadata g (d := 928) (by decide)).trans (congrArg word src.pending.header.streamTable),
    bank.value _ _ List.mem_cons_self,ar.lookup_result ok,ar.lookup ok,rfl,rfl⟩

end Quic.ConnTell.Registered
