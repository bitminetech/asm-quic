import Proofs.QuicOnStreamWriteDropGeometry

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamDrop.Registered (rxWord stackWritable)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {p : Profile} {b : Buffers}


namespace Geometry
variable (g : Geometry p b)
include g

theorem errorStack {r} (h : r ∈ [(b.resetBuffers p).stackRead p, ((b.resetBuffers p).drop p).stackRead p, ((b.resetBuffers p).receiver p).stackRead p]) :
    (b.resetBuffers p).errorRegion.Disjoint r := by
  apply apart_symm
  apply disjoint_of_end
  change _ ≤ (b.error p).toNat
  rw [g.error.2.1]
  exact Nat.le_trans (g.resetFrames.below _ h) (Nat.le_add_right _ _)

theorem resetGeo : StreamResetLocal.Registered.Geometry p (b.resetBuffers p) := by
  have rf := g.resetFrames
  have outer := rf.reset
  have err := g.errorBound
  have off := g.offsetBound
  have root := g.resetReturn
  have dead : ∀ r ∈ remainder b p, ¬ r.Contains (b.resetBuffers p).ret :=
    fun r h => (List.pairwise_cons.mp
      (show (b.code p :: remainder b p).Pairwise Region.Disjoint from g.images_apart)).1 r h _ root
  refine ⟨g.dropGeo, g.dropRoom, rf.room, outer.valid g.scratch, g.executable g.resetCode,
    err.valid g.scratch, g.error.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact g.arenaStack err
    · exact g.arenaStack outer
    · exact g.arenaText g.resetCode
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact g.offsetStack (.head _)
    · exact g.stackText off g.resetCode
  · intro r h
    simp only [List.mem_append, StreamResetLocal.Registered.images, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g.errorStack (.head _)
    · exact g.errorStack (.tail _ (.head _))
    · exact g.errorStack (.tail _ (.tail _ (.head _)))
    · exact g.stackText err g.resetCode
    · exact g.stackText err g.dropCode
    · exact g.stackText err g.recvCode
    · exact g.stackText err g.freeCode
  · intro r h
    simp only [List.mem_append, StreamResetLocal.Registered.images, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact apart_symm (disjoint_of_end rf.frames)
    · exact apart_symm (disjoint_of_end rf.recvLower)
    · exact g.stackText outer g.resetCode
    · exact g.stackText outer g.dropCode
    · exact g.stackText outer g.recvCode
    · exact g.stackText outer g.freeCode
  · intro r h
    simp only [List.mem_append, StreamResetLocal.Registered.images, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact apart_symm (g.stackText rf.drop g.resetCode)
    · exact apart_symm (g.stackText rf.receive g.resetCode)
    · exact g.resetDrop
    · exact g.resetReceive
    · exact g.resetFree
  · intro r h
    simp only [List.mem_append, StreamResetLocal.Registered.images, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead _ (by simp [remainder])
    · exact apart_symm (g.arenaText (r := b.code p) (by simp [Buffers.images])) _ root
    · exact apart_symm (g.stackText rf.reset (t := b.code p) (by simp [Buffers.images])) _ root
    · exact apart_symm (g.stackText rf.drop (t := b.code p) (by simp [Buffers.images])) _ root
    · exact apart_symm (g.stackText rf.receive (t := b.code p) (by simp [Buffers.images])) _ root
    · exact dead _ (by simp [remainder, StreamResetLocal.Registered.images])
    · exact dead _ (by simp [remainder, StreamResetLocal.Registered.images])
    · exact dead _ (by simp [remainder, StreamResetLocal.Registered.images])

end Geometry

end Quic.OnStreamWrite.Registered
