import Proofs.QuicCryptoOutAllocationGeometry
import Proofs.QuicCryptoOutPublic
import Proofs.QuicStreamFreeView
import Proofs.QuicHistoryReserveHandoff

namespace Quic.CryptoOut.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapAlloc.Registered (stateBytes requestWord expected outputBytes)
open Quic.HistoryReserve.Registered (allocationBytes allocationWord)


set_option maxHeartbeats 900000

variable {p : Profile} {b : Buffers} {m a : Bytes}
open Quic.HeapAlloc.Registered (publicKey)

structure Staged (p : Profile) (b : Buffers) (m a : Bytes) : Prop where
  heap : Nonempty (Heap a b.extent)
  state : Mirror b.extent (view m b.state) a
  amount : wordAt m (b.allocRequest p) = BitVec.ofNat 64 room


theorem Staged.actual (k : Staged p b m a) :
    Nonempty (Heap (stateBytes m (b.allocBuffers p)) (b.allocBuffers p).extent) := by
  obtain ⟨heap⟩ := k.heap
  exact ⟨StreamDropRx.viewHeap heap k.state⟩

theorem Staged.request (k : Staged p b m a) :
    requestWord m (b.allocBuffers p) = room := by
  have eq := congrArg BitVec.toNat k.amount
  rw [wordAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8),Nat.mod_eq_of_lt (by decide : room < 2^64)] at eq
  exact eq

attribute [local irreducible] readLE select expected

theorem Staged.key (k : Staged p b m a) :
    publicKey m (b.allocBuffers p) = (choiceInfo a room).key (b.allocBuffers p) room ∧
    select (stateBytes m (b.allocBuffers p)) (readLE (stateBytes m (b.allocBuffers p)) heapSizeField 8)
      (requestWord m (b.allocBuffers p)) = (choiceInfo a room).pick := by
  obtain ⟨heap⟩ := k.heap
  have pair : HeapMatch (StreamDropRx.viewHeap (actual := stateBytes m (b.allocBuffers p)) heap k.state) heap :=
    ⟨rfl,rfl,rfl⟩
  have eq := pair.choice room
  rw [← eq]
  unfold publicKey
  dsimp only
  rw [k.request]
  exact ⟨rfl,rfl⟩

theorem Geometry.outputApart (g : Geometry p b) (size : 1480 ≤ b.extent) :
    (b.allocRequest p + 8).toNat + 8 ≤ b.state.toNat ∨ b.state.toNat + b.extent ≤ (b.allocRequest p + 8).toNat := by
  have dis := g.stateApart (by simp : b.stack p ∈ _)
  have apart : b.arena.Disjoint (Region.mk (b.allocRequest p + 8) 8) :=
    fun v i o => dis v i (submem (Geometry.inStack g.output.1) o)
  by_cases cmp : (b.allocRequest p + 8).toNat ≤ b.state.toNat
  · left
    apply Classical.byContradiction
    intro bad
    exact apart b.state ⟨Nat.le_refl _,by change _ < b.state.toNat + b.extent; omega⟩
      ⟨cmp,by change _ < (b.allocRequest p + 8).toNat+8; omega⟩
  right
  apply Classical.byContradiction
  intro bad
  exact apart (b.allocRequest p + 8) ⟨by change b.state.toNat ≤ _; omega,
    by change _ < b.state.toNat + b.extent; omega⟩
    ⟨Nat.le_refl _,by change _ < (b.allocRequest p + 8).toNat+8; omega⟩


def AllocBytes (b : Buffers) (p : Profile) (a : Bytes) (m : Bytes) :=
  wordAt m (b.allocRequest p + 8) = BitVec.ofNat 64 (result a room).payload ∧
  Mirror b.extent (view m b.state) ((result a room).after a)

theorem Staged.allocated (h : Staged p b m a) (geo : Geometry p b) :
    AllocBytes b p a (outputBytes m (b.allocBuffers p)) := by
  obtain ⟨heap⟩ := h.heap
  have lower : 1480 ≤ b.extent := by
    have := heap.containsHeap
    unfold fixedBytes at this
    omega
  obtain ⟨eq,bytes⟩ := allocationBytes (p := b.allocBuffers p) heap h.state
    h.request (geo.outputApart lower)
  have fit : (expected m (b.allocBuffers p)).payload < 2^64 := by
    rw [eq]
    cases sel : select a (blockBytes heap.top) room with
    | none =>
      unfold result
      rw [heap.size,sel]
      exact Nat.zero_lt_succ _
    | some tuple =>
      obtain ⟨w,o,d⟩ := tuple
      have within := (success_fits heap sel).2
      have pos : 0 < room := by decide
      have size : b.state.toNat + b.extent ≤ 2^64 := geo.state
      omega
  exact ⟨congrArg (BitVec.ofNat 64) ((allocationWord fit).trans
    (congrArg HeapAlloc.Result.payload eq)),bytes⟩

end Quic.CryptoOut.Registered
