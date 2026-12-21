import Proofs.QuicConnTellCalls
import Proofs.QuicConnTellConn
import Expected.QuicConnTellRegions

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (submem subvalid)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def spanStart {p : Profile} (i : Site p) (setup : Nat) := callOffset i - setup

def matchesSpan {p : Profile} (i : Site p) (d : Nat) (text : List UInt8) :=
  0 < text.length ∧ spanStart i d + d = callOffset i ∧
    spanStart i d + text.length ≤ (fetchImage p).length ∧
    ((fetchImage p).drop (spanStart i d)).take text.length = text

theorem connWindow (p : Profile) (closing : Bool) :
    let i := connSite p closing
    let s := (ConnHandle.Registered.incoming p)[if closing then 2 else 1]'(by cases p <;> cases closing <;> decide)
    (callSite i).entry = ConnHandle.Registered.linkedEntry p ∧
    (callSite i).edge.site = ConnHandle.Registered.linkedEntry p + BitVec.ofInt 64 s.offset ∧
    matchesSpan i s.setup.length (s.setup ++ s.call ++ s.continuation) := by
  cases p <;> cases closing <;> unfold matchesSpan <;> decide +kernel

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}

theorem Located.span (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b)
    (full : readsImage read b.entry (fetchImage p)) {i : Site p} {d : Nat} {text : List UInt8}
    (ok : matchesSpan i d text) :
    let v := (calls i).actualCall - BitVec.ofNat 64 d
    inside (b.code p) v text.length ∧ readsImage read v text := by
  obtain ⟨pos,idx,fit,eq⟩ := ok
  dsimp only
  rw [loc.call resolved base,← idx,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel]
  refine ⟨inside_offset g.code fit pos,?_⟩
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add,full _ (by omega)]
  have sub := congrArg (fun xs : List UInt8 => xs[k]?) eq
  simp only [List.getElem?_take,List.getElem?_drop,if_pos hk,
    List.getElem?_eq_getElem hk,List.getElem?_eq_getElem (show spanStart i d+k < (fetchImage p).length by omega)] at sub
  exact congrArg UInt8.toBitVec (Option.some.inj sub)

theorem Located.connLinked (closing : Bool) (loc : Located l calls b) (resolved : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) (g : Geometry p b)
    (full : readsImage read b.entry (fetchImage p))
    (can : ∀ v n, inside (b.code p) v n → exec v n)
    {out : Address} (dst : inside b.list out 8) :
    ConnHandle.Registered.LinkedCall p (calls (connSite p closing)) read exec out := by
  obtain ⟨entry,site,matchBytes⟩ := connWindow p closing
  obtain ⟨hit,readBack⟩ := loc.span resolved base g full matchBytes
  exact ⟨(resolved _).1.trans entry,_,List.getElem_mem (n := if closing then 2 else 1) (by cases p <;> cases closing <;> decide),
    (resolved _).2.1.trans site,subvalid g.code hit,can _ _ hit,
    fun x hx insideCode => g.separateReads b.list (by simp [Buffers.exclusive]) _ (by simp)
      x (submem dst hx) (submem hit insideCode),readBack⟩

end Quic.ConnTell.Registered
