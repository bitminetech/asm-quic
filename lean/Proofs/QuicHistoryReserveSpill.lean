import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveSpan

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

variable {j : Nat}

structure ScratchSlot (p : Profile) (j : Nat) : Prop where
  fit : j+8 ≤ frameSize p
  align : j % 8 = 0
  apart : ∀ i < saveCount p, Separate j (savePos p i)

theorem argumentSlot (p : Profile) : ScratchSlot p (argumentOffset p) := by
  cases p <;> constructor <;> first | decide | (intro i h; simp [argumentOffset,saveCount,savePos,Separate] at *;omega)

theorem releaseSlot (p : Profile) : ScratchSlot p (argumentOffset p+16) := by
  cases p <;> constructor <;> first | decide | (intro i h; simp [argumentOffset,saveCount,savePos,Separate] at *;omega)

theorem ScratchSlot.stack (h : ScratchSlot p j) : j+8 ≤ stackLimit p :=
  Nat.le_trans h.fit (Nat.sub_le _ _)

theorem ScratchSlot.within (h : ScratchSlot p j) (d : Data p) :
    inside (d.b.frame p) (slot d.b p j) 8 :=
  inside_offset ((frameWithin d).valid d.valid.frame) h.fit (by decide)

theorem ScratchSlot.top (h : ScratchSlot p j) (d : Data p) :
    (slot d.b p j).toNat + 8 ≤ 2^64 :=
  Nat.le_trans (slotWithin d h.stack).2 d.valid.frame

theorem ScratchSlot.even (h : ScratchSlot p j) (d : Data p) :
    (slot d.b p j).toNat % 8 = 0 :=
  slotAlign d (by have := h.stack;omega) h.align

theorem oldFits (d : Data p) : payload d.a.historyBlock < 2^64 := by
  have := (oldBounds d.l).1
  have := d.l.admitted.1
  omega

theorem freePosition {read : Address → BitVec 8} (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    {j next : Nat} {o : Address} (off : (branch p .free).offset = j)
    (delta : entry p - target p .free = -(BitVec.ofNat 64 j + o))
    (last : j + p.callLength = next) :
    Offset d.b.entry j + o = d.b.release ∧
      HeapFree.Registered.returnPC d.freeLoad = Offset d.b.entry next := by
  obtain ⟨pc,call⟩ := nestedPC h.origin h.release
  rw [h.pc,off] at pc
  rw [h.pc,delta,h.releasePC] at call
  refine ⟨by unfold Offset;bv_omega,?_⟩
  subst next
  simp only [HeapFree.Registered.returnPC,pc,Offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem allocPosition {read : Address → BitVec 8} (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    {j next : Nat} {o : Address} (off : (branch p .alloc).offset = j)
    (delta : entry p - target p .alloc = -(BitVec.ofNat 64 j + o))
    (last : j + p.callLength = next) :
    Offset d.b.entry j + o = d.b.allocator ∧
      HeapAlloc.Registered.returnPC d.allocLoad = Offset d.b.entry next := by
  obtain ⟨pc,call⟩ := nestedPC h.origin h.allocation
  rw [h.pc,off] at pc
  rw [h.pc,delta,h.allocatorPC] at call
  refine ⟨by unfold Offset;bv_omega,?_⟩
  subst next
  simp only [HeapAlloc.Registered.returnPC,pc,Offset,BitVec.ofNat_add,BitVec.add_assoc]

end Quic.HistoryReserve.Registered
