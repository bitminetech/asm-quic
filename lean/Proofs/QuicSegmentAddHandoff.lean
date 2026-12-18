import Proofs.QuicSegmentAddAllocationGeometry
import Proofs.QuicSegmentAddPublic
import Proofs.QuicStreamFreeView
import Proofs.QuicHistoryReserveHandoff

namespace Quic.SegmentAdd.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapAlloc.Registered (stateBytes requestWord expected outputBytes)
open Quic.HistoryReserve.Registered (allocationBytes allocationWord)


set_option maxHeartbeats 900000

variable {p : Profile} {b : Buffers} {m a : Bytes} {g : Gap}
open Quic.HeapAlloc.Registered (publicKey)

def Mirror (n : Nat) (a b : Bytes) := ∀ i < n, a i = b i

structure Staged (p : Profile) (b : Buffers) (m a : Bytes) (g : Gap) : Prop where
  heap : Nonempty (Heap a b.extent)
  state : Mirror b.extent (view m b.state) a
  amount : wordAt m (b.request p) = BitVec.ofNat 64 g.requested
  fits : g.requested < 2^64

theorem Staged.actual (k : Staged p b m a g) :
    Nonempty (Heap (stateBytes m (b.allocBuffers p)) (b.allocBuffers p).extent) := by
  obtain ⟨heap⟩ := k.heap
  exact ⟨StreamDropRx.viewHeap heap k.state⟩

theorem Staged.request (k : Staged p b m a g) :
    requestWord m (b.allocBuffers p) = g.requested := by
  have eq := congrArg BitVec.toNat k.amount
  rw [wordAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8),Nat.mod_eq_of_lt k.fits] at eq
  exact eq

attribute [local irreducible] readLE select expected

theorem Staged.key (k : Staged p b m a g) :
    publicKey m (b.allocBuffers p) = (choiceInfo a g.requested).key (b.allocBuffers p) g.requested ∧
    select (stateBytes m (b.allocBuffers p)) (readLE (stateBytes m (b.allocBuffers p)) heapSizeField 8)
      (requestWord m (b.allocBuffers p)) = (choiceInfo a g.requested).pick := by
  obtain ⟨heap⟩ := k.heap
  have pair : HeapMatch (StreamDropRx.viewHeap (actual := stateBytes m (b.allocBuffers p)) heap k.state) heap :=
    ⟨rfl,rfl,rfl⟩
  have eq := (pair.choice g).1
  rw [← eq]
  unfold publicKey
  dsimp only
  rw [k.request]
  exact ⟨rfl,rfl⟩

theorem Geometry.outputApart (g : Geometry p b) (size : 1480 ≤ b.extent) :
    (b.output p).toNat + 8 ≤ b.state.toNat ∨ b.state.toNat + b.extent ≤ (b.output p).toNat := by
  have dis := g.stateApart (by simp : b.stack p ∈ _)
  have apart : b.arena.Disjoint (Region.mk (b.output p) 8) :=
    fun v i o => dis v i (submem (Geometry.inStack g.output.1) o)
  by_cases cmp : (b.output p).toNat ≤ b.state.toNat
  · left
    apply Classical.byContradiction
    intro bad
    exact apart b.state ⟨Nat.le_refl _,by change _ < b.state.toNat + b.extent; omega⟩
      ⟨cmp,by change _ < (b.output p).toNat+8; omega⟩
  right
  apply Classical.byContradiction
  intro bad
  exact apart (b.output p) ⟨by change b.state.toNat ≤ _; omega,
    by change _ < b.state.toNat + b.extent; omega⟩
    ⟨Nat.le_refl _,by change _ < (b.output p).toNat+8; omega⟩


def AllocBytes (b : Buffers) (p : Profile) (a : Bytes) (g : Gap) (m : Bytes) :=
  wordAt m (b.output p) = BitVec.ofNat 64 (g.freshNode a) ∧
  Mirror b.extent (view m b.state) ((result a g.requested).after a)

theorem Staged.allocated (h : Staged p b m a g) (geo : Geometry p b) :
    AllocBytes b p a g (outputBytes m (b.allocBuffers p)) := by
  obtain ⟨heap⟩ := h.heap
  have lower : 1480 ≤ b.extent := by
    have := heap.containsHeap
    unfold fixedBytes at this
    omega
  obtain ⟨eq,bytes⟩ := allocationBytes (p := b.allocBuffers p) heap h.state
    h.request (geo.outputApart lower)
  have fit : (expected m (b.allocBuffers p)).payload < 2^64 := by
    rw [eq]
    cases sel : select a (blockBytes heap.top) g.requested with
    | none =>
      unfold result
      rw [heap.size,sel]
      exact Nat.zero_lt_succ _
    | some tuple =>
      obtain ⟨w,o,d⟩ := tuple
      have room := (success_fits heap sel).2
      have pos : 0 < g.requested := by unfold Gap.requested;omega
      have size : b.state.toNat + b.extent ≤ 2^64 := geo.state
      omega
  exact ⟨congrArg (BitVec.ofNat 64) ((allocationWord fit).trans
    (congrArg HeapAlloc.Result.payload eq)),bytes⟩

end Quic.SegmentAdd.Registered
