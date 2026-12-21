import Proofs.QuicFramesOutAckGeometry
import Proofs.QuicStreamFreeRelease

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (Edge readsImage submem subvalid)

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

def windowBytes (e : Edge) := e.setup ++ e.call ++ e.resume

def Window (p : Profile) (j : Call) (e : Edge) :=
  let d := j.offset p - e.setup.length
  e.setup.length ≤ j.offset p ∧ d + (windowBytes e).length ≤ (fetchImage p).length ∧
  0 < (windowBytes e).length ∧
  ((fetchImage p).drop d).take (windowBytes e).length = windowBytes e

theorem Window.loaded {j : Call} {e : Edge} (w : Window p j e)
    (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} (text : readsImage read b.entry (fetchImage p)) :
    let pc := (calls (j.index p)).actualCall
    let start := pc - BitVec.ofNat 64 e.setup.length
    e.setup.length ≤ pc.toNat ∧ inside (b.code p) start (windowBytes e).length ∧
    readsImage read start (windowBytes e) := by
  dsimp only
  rw [j.atCall base placed bound]
  obtain ⟨len,fit,pos,slice⟩ := w
  have off := (j.coordinate p).2.2.2
  unfold Call.next at off
  have here : (b.entry + BitVec.ofNat 64 (j.offset p)).toNat = b.entry.toNat + j.offset p :=
    offset_nat g.code (d := j.offset p) (w := 1) (by change _ ≤ (fetchImage p).length;omega) (by decide)
  have eq : b.entry + BitVec.ofNat 64 (j.offset p) - BitVec.ofNat 64 e.setup.length =
      b.entry + BitVec.ofNat 64 (j.offset p-e.setup.length) := by
    rw [← BitVec.add_sub_cancel (b.entry + BitVec.ofNat 64 (j.offset p-e.setup.length))
      (BitVec.ofNat 64 e.setup.length),BitVec.add_assoc,← BitVec.ofNat_add,Nat.sub_add_cancel len]
  rw [here,eq]
  exact ⟨by omega,inside_offset g.code fit pos,text.part fit slice⟩

theorem ackWindow (p : Profile) :
    Window p .ack (AckFrame.Registered.linkMap p).incoming := by
  unfold Window
  cases p <;> decide +kernel

theorem ackLinked (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (text : readsImage read b.entry (fetchImage p))
    (permission : ∀ v n, inside (b.code p) v n → exec v n) (r : Address) :
    AckFrame.Registered.callerBinding (calls (Call.ack.index p)) (ackBuffers p b r) read exec := by
  have dest : (callSite (Call.ack.index p)).entry = (AckFrame.Registered.linkMap p).entry :=
    by cases p <;> rfl
  have site : (callSite (Call.ack.index p)).edge.site =
      (AckFrame.Registered.linkMap p).incoming.site := by cases p <;> rfl
  obtain ⟨entry,call,_⟩ := bound (Call.ack.index p)
  obtain ⟨len,span,bytes⟩ := (ackWindow p).loaded g base placed bound text
  exact ⟨entry.trans dest,call.trans site,len,subvalid g.code span,
    fun _ h k => (g.codeProtected (submem span k)).2.2.2.2 (submem g.ackOut h),
    fun _ h k => (g.codeProtected (submem span k)).2.2.1 h,
    fun _ h k => (g.codeProtected (submem span k)).2.2.2.2 (submem (g.ackStack r) h),
    permission _ _ span,bytes⟩

end Quic.FramesOut.Registered
