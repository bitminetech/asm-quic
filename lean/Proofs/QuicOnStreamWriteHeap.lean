import Proofs.QuicOnStreamWriteLimits
import Proofs.QuicHistoryReserveHandoff

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapAlloc.Registered (stateBytes requestWord expected outputBytes)
open Quic.HistoryReserve.Registered (allocationBytes allocationWord)

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Input}

theorem Agrees.heap (h : Agrees b m x) (p : Profile) (nz : x.offset ≠ 0) :
    Nonempty (Heap (stateBytes m (b.allocBuffers p)) (b.allocBuffers p).extent) := by
  obtain ⟨heap,_⟩ := h.valid.owner nz
  have same : ∀ i < x.extent, stateBytes m (b.allocBuffers p) i = x.arena i :=
    fun i hi => h.state i (by rwa [h.extent])
  change Nonempty (Heap _ b.extent)
  rw [h.extent]
  exact ⟨StreamDropRx.viewHeap heap same⟩

theorem Agrees.amount (h : Agrees b m x)
    (amt : wordAt m (b.request p) = BitVec.ofNat 64 (16 + x.count)) :
    requestWord m (b.allocBuffers p) = 16 + x.count := by
  have size := h.eventBound
  have room := h.valid.payload
  have eq := congrArg BitVec.toNat amt
  rw [wordAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8),Nat.mod_eq_of_lt (by omega)] at eq
  exact eq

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

def AllocBytes (b : Buffers) (p : Profile) (x : Input) (m : Bytes) :=
  wordAt m (b.output p) = BitVec.ofNat 64 x.chunk ∧
  Mirror b.extent (view m b.state) (x.allocation.after x.arena)

theorem Agrees.allocated (h : Agrees b m x) (g : Geometry p b) (nz : x.offset ≠ 0)
    (amt : wordAt m (b.request p) = BitVec.ofNat 64 (16 + x.count)) :
    AllocBytes b p x (outputBytes m (b.allocBuffers p)) := by
  obtain ⟨heap,own⟩ := h.valid.owner nz
  let original : Heap x.arena (b.allocBuffers p).extent := by
    change Heap _ b.extent
    rw [h.extent]
    exact heap
  obtain ⟨eq,bytes⟩ := allocationBytes (p := b.allocBuffers p) original h.state
    (h.amount amt) (g.outputApart h.lower)
  have fit : (expected m (b.allocBuffers p)).payload < 2^64 := by
    rw [eq]
    change x.chunk < 2^64
    by_cases zero : x.chunk = 0
    · omega
    have := (available heap own zero).fits
    have := g.state
    change b.state.toNat + b.extent ≤ 2^64 at this
    have := h.extent
    omega
  refine ⟨?_,bytes⟩
  exact congrArg (BitVec.ofNat 64) ((allocationWord fit).trans (congrArg Result.payload eq))

end Quic.OnStreamWrite.Registered
