import Proofs.QuicStreamOutWriterAccess
import Proofs.QuicStreamOutIndex

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.StreamFree.Registered (submem subvalid subinside readsImage)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p} {layout : WriterMap p}
    {s : State} {job : Transfer}

theorem writer_edge (p : Profile) :
    let c := callSite (writerSite p)
    c.entry = (StreamFrame.Registered.linkMap p).entry ∧
    c.edge ∈ (StreamFrame.Registered.linkMap p).incoming := by
  cases p <;> exact ⟨rfl,List.mem_cons_self⟩

theorem writer_window (p : Profile) :
    let e := (callSite (writerSite p)).edge
    let d := Call.data.offset p - e.setup.length
    let text := e.setup ++ e.call ++ e.resume
    d + text.length ≤ (fetchImage p).length ∧
      0 < text.length ∧ ((fetchImage p).drop d).take text.length = text ∧
      e.setup.length ≤ Call.data.offset p ∧ Call.data.offset p < (fetchImage p).length := by
  cases p <;> decide +kernel

theorem Geometry.writerLink (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (text : readsImage read b.entry (fetchImage p))
    (permission : ∀ v n, inside (b.code p) v n → exec v n)
    (room : s.wire.length ≤ b.q.room) :
    StreamFrame.Registered.callerBinding (calls (writerSite p))
      (writer b calls layout s job) read exec := by
  obtain ⟨entry,mem⟩ := writer_edge p
  obtain ⟨dest,atPC,_⟩ := bound (writerSite p)
  refine ⟨dest.trans entry,_,mem,atPC,?_⟩
  have coord : (calls (writerSite p)).actualCall = b.entry + BitVec.ofNat 64 (Call.data.offset p) :=
    Call.data.atCall linked placed bound
  let e := (callSite (writerSite p)).edge
  let d := Call.data.offset p - e.setup.length
  let span := e.setup ++ e.call ++ e.resume
  have eq : b.entry + BitVec.ofNat 64 (Call.data.offset p) - BitVec.ofNat 64 e.setup.length =
      b.entry + BitVec.ofNat 64 d := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    dsimp only [d,e]
    cases p <;> rfl
  rw [coord,eq]
  obtain ⟨fit,pos,piece,setup,site⟩ := writer_window p
  have area : inside (b.code p) (b.entry + BitVec.ofNat 64 d) span.length :=
    inside_offset g.code fit pos
  have pc : (b.entry + BitVec.ofNat 64 (Call.data.offset p)).toNat =
      b.entry.toNat + Call.data.offset p := offset_nat g.code (w := 1) site (by decide)
  have apart (r) (hr : r ∈ b.exclusive p) (v) (h : r.Contains v)
      (t : (Region.mk (b.entry + BitVec.ofNat 64 d) span.length).Contains v) :=
    g.separateReads r hr (b.code p) (by simp) v h (submem area t)
  refine ⟨by rw [pc];omega,subvalid g.code area,?_,?_,?_,?_,permission _ _ area,text.part fit piece⟩
  · exact apart b.record (by simp [Buffers.exclusive])
  · exact fun v h => apart (b.stack p) (by simp [Buffers.exclusive]) v
      (submem (g.writerInside (calls := calls) (layout := layout) (s := s) (job := job)) h)
  · exact fun v h => apart b.wire (by simp [Buffers.exclusive]) v
      ((g.writerWire (calls := calls) (layout := layout) (job := job) room).2 v h)
  · exact fun v h => apart (b.stack p) (by simp [Buffers.exclusive]) v
      (submem (g.localInside (off := 64) (n := 16) (by decide) (by decide)) h)

end Quic.StreamOut.Registered
