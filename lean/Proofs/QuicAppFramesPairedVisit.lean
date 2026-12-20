import Proofs.QuicAppFramesWriterTrace

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

variable {src : StreamOut.Source} {f : UInt64} {ls : StreamOut.Losses} {z : State}

def hybrid (b : Buffers) (m t : Bytes) : StreamOut.QueueView :=
  ⟨(originalView b t).metadata,(originalView b m).payload⟩

/-- Only the headers justified by the queue provenance need to agree. -/
theorem Loans.hybridFrames (loans : Loans b (wordAt m) header payload)
    (headers : Headers b m t header) (hx : Slot.assigned src f ls ∈ b.slots)
    {key : StreamOut.Source} (queue : key.queue = src.queue) (size : key.arena = b.q.arena) :
    StreamOut.FrameAgreement key (hybrid b m t) (originalView b m) := by
  intro r fit arena
  have same (rep : StreamFrame.representable r) :
      let req := StreamFrame.readRequest r rep (StreamFrame.plan r rep)
      StreamRead.reference req r.queue (originalView b t).metadata (originalView b m).payload =
        StreamRead.reference req r.queue (originalView b m).metadata (originalView b m).payload := by
    intro req
    let k : StreamRead.Public := ⟨0,0,0,b.stream src.slot,b.arena,0,0,b.output,req,r.queue⟩
    have bound : k.values.arenaExtent = b.q.arena := arena.trans size
    have borrow : StreamOut.Registered.Borrow k (wordAt m) (wordAt t) header payload := by
      refine ⟨loans.reader _ _ _ hx k (fit.trans queue) rfl bound,?_⟩
      intro i live valid
      rw [bound] at valid
      exact (headers i live valid).symm
    exact borrow.read (x := (originalView b m).payload) (y := (originalView b m).payload) (fun _ _ _ => rfl)
  simp only [hybrid]
  unfold StreamFrame.reference
  split
  · rfl
  split
  next rep =>
    split
    · rfl
    split
    · rfl
    · simp only [same rep]
  · rfl

theorem pairedVisit (loans : Loans b (wordAt m) header payload)
    (headers : Headers b m t header) (hx : Slot.assigned src f ls ∈ b.slots)
    (h : Same s z) :
    Same (AppFrames.visit (readRequest b m) s (.assigned ⟨src,originalView b m,f,ls⟩))
      (AppFrames.visit (readRequest b t) z (.assigned ⟨src,originalView b t,f,ls⟩)) := by
  let a : Stream := ⟨src,originalView b m,f,ls⟩
  let d : Stream := ⟨src,originalView b t,f,ls⟩
  let key := source (readRequest b m) s a
  have eq : source (readRequest b t) z d = key := by
    simp only [key,source,State.room,a,d,h.conn,h.length,readRequest,request]
  have frames := loans.hybridFrames headers hx (key := key)
    (by simp only [key,a,source]) (by simp only [key,a,source,readRequest,request])
  have fixed := StreamOut.fixed_reference key f ls s.gate
    (before := s.packet) (after := s.packet) (fun _ _ => rfl) frames
  have pub := StreamOut.paired_reference key f ls s.gate
    (v := hybrid b m t) (w := originalView b t) rfl h.packet
  have same : StreamOut.Same (runStream (readRequest b m) s a) (runStream (readRequest b t) z d) := by
    unfold runStream
    rw [eq,← h.gate]
    exact ⟨fixed.flags.symm.trans pub.flags,fixed.losses.symm.trans pub.losses,
      fixed.sent.symm.trans pub.sent,fixed.conn.symm.trans pub.conn,fixed.gate.symm.trans pub.gate,
      fun i hi => (fixed.packet i hi).symm.trans (pub.packet i hi),
      (congrArg List.length fixed.wire.symm).trans pub.length⟩
  refine ⟨h.flags,h.pending,same.conn,same.gate,same.packet,?_,?_⟩
  · exact (List.length_append).trans ((congr (congrArg Nat.add h.length) same.length).trans
      List.length_append.symm)
  · funext i
    change (if i = src.slot then some (Update.mk (runStream (readRequest b m) s a).flags
        (runStream (readRequest b m) s a).losses (runStream (readRequest b m) s a).sent) else s.changed i) =
      (if i = src.slot then some (Update.mk (runStream (readRequest b t) z d).flags
        (runStream (readRequest b t) z d).losses
        (runStream (readRequest b t) z d).sent) else z.changed i)
    rw [same.flags,same.losses,same.sent,h.changed]

end Quic.AppFrames.Registered
