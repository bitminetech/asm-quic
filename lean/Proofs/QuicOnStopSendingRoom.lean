import Proofs.QuicOnStopSendingWindow

namespace Quic.OnStopSending.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def depth (p : Profile) := StreamDrop.Registered.stackWritable p

theorem depthRoom (p : Profile) : 2 * depth p ≤ PeerStream.Registered.writable p ∧
    depth p < 2^64 ∧ p.stack ≤ depth p := by
  cases p <;> decide +kernel

theorem Geometry.childBelow (g : Geometry p b) : 2 * depth p ≤ (b.childSP p).toNat := by
  rw [← g.peerStack]
  exact Nat.le_trans (depthRoom p).1 (childRoom g)

theorem Geometry.dropNat (g : Geometry p b) :
    ((b.drop p).stackBase p).toNat = (b.childSP p).toNat - depth p := by
  have := (depthRoom p).2.1
  have := g.childBelow
  change (b.childSP p - BitVec.ofNat 64 (depth p)).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (depthRoom p).2.1]

theorem Geometry.receiverNat (g : Geometry p b) :
    ((b.receiver p).stackBase p).toNat = (b.childSP p).toNat - 2 * depth p := by
  have := (depthRoom p).2.1
  have := g.childBelow
  have eq : StreamDropRx.Registered.stackWritable p = depth p := by cases p <;> rfl
  unfold StreamDropRx.Registered.Buffers.stackBase
  rw [eq]
  change ((b.drop p).stackBase p - BitVec.ofNat 64 (depth p)).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,g.dropNat,BitVec.toNat_ofNat]; omega),
    g.dropNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (depthRoom p).2.1]
  omega

theorem Geometry.dropRead (g : Geometry p b) :
    inside (b.stack p) ((b.drop p).stackBase p) (depth p + p.stack) ∧
    inside (b.stack p) ((b.receiver p).stackBase p) (StreamDropRx.Registered.stackWritable p + p.stack) := by
  have := (depthRoom p).1
  have := g.below
  have eq : StreamDropRx.Registered.stackWritable p = depth p := by cases p <;> rfl
  simp only [inside,Buffers.stack,eq,g.stack_nat,g.dropNat,g.receiverNat,g.child_nat,g.fp_nat]
  unfold writable at *
  omega

theorem Geometry.dropWrite (g : Geometry p b) :
    inside (b.peer.scratch p) ((b.drop p).stackBase p) (depth p) ∧
    inside (b.peer.scratch p) ((b.receiver p).stackBase p) (StreamDropRx.Registered.stackWritable p) := by
  have := (depthRoom p).1
  have := g.below
  have eq : StreamDropRx.Registered.stackWritable p = depth p := by cases p <;> rfl
  simp only [inside,PeerStream.Registered.Buffers.scratch,eq,g.stackEq,g.stack_nat,
    g.dropNat,g.receiverNat,g.child_nat,g.fp_nat]
  unfold writable at *
  omega

theorem dropIncoming {l : Load p} {c : Calls p} {read : Address → BitVec 8}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p)) :
    StreamDrop.Registered.callerBinding c.drop (b.drop p) read ∧
      StreamDrop.Registered.Setup c.drop (b.drop p) read :=
  dropBinding g e r link image (fun _ => submem g.dropRead.1) (fun _ => submem g.dropRead.2)

theorem dropInside (g : Geometry p b) : (b.code p).Contains (b.dropResume p) := by
  unfold Buffers.dropResume
  apply g.site
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

end Quic.OnStopSending.Registered
