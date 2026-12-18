import Proofs.QuicHeapAllocRebuild
import Proofs.QuicSegmentAddGaps

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

variable {m : Bytes} {size addr count i n k base want order : Nat} {h : Heap m size}

/-- A live allocation with at least count bytes available at the payload start. -/
def Live (h : Heap m size) (addr count : Nat) :=
  ∃ b ∈ h.blocks, b.free = false ∧ addr = h.start + b.offset + headerBytes ∧
    headerBytes + count ≤ blockBytes b.order

def Slot (h : Heap m size) (addr : Nat) :=
  (fixedBytes ≤ addr ∧ addr + 8 ≤ h.start ∧ addr % 8 = 0) ∨ Live h addr 8

theorem Live.bounds (a : Live h addr count) :
    h.start < addr ∧ addr + count ≤ size ∧ addr % 8 = 0 := by
  obtain ⟨b,hb,_,rfl,len⟩ := a
  obtain ⟨lo,_,alignment,bound,_,_⟩ := h.headers b hb
  have multiple : b.offset % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd b.offset (Nat.dvd_of_mod_eq_zero (block_aligned lo)),alignment]
  have := h.startAligned
  have := h.containsHeap.2
  unfold headerBytes at *
  omega

theorem Live.take (a : Live h addr count) (le : k ≤ count) : Live h addr k := by
  obtain ⟨b,hb,live,e,len⟩ := a
  exact ⟨b,hb,live,e,by omega⟩

theorem Slot.bounds (a : Slot h addr) : addr + 8 ≤ size ∧ addr % 8 = 0 := by
  rcases a with fixed|live
  · have := h.containsHeap.2
    omega
  · exact live.bounds.2

theorem Slot.apart (a : Slot h addr) (b : Live h n count) (ne : addr ≠ n) :
    addr + 8 ≤ n ∨ n + count ≤ addr := by
  rcases a with fixed|live
  · have := b.bounds.1
    omega
  · obtain ⟨u,hu,_,ea,la⟩ := live
    obtain ⟨v,hv,_,eb,lb⟩ := b
    have sep := separate h hu hv (by rintro rfl;omega)
    unfold Apart at sep
    omega

theorem Live.owns (a : Live h addr count) (lo : addr ≤ i) (hi : i < addr+count) :
    Owned h i := by
  obtain ⟨b,hb,live,e,len⟩ := a
  exact ⟨b,hb,live,by unfold Payload;omega⟩

def Writable (h : Heap m size) (i : Nat) := (fixedBytes ≤ i ∧ i < h.start) ∨ Owned h i

theorem Slot.writable (a : Slot h addr) (lo : addr ≤ i) (hi : i < addr+8) :
    Writable h i := by
  rcases a with fixed|live
  · exact .inl (by omega)
  · exact .inr (live.owns lo hi)

def rewriteArena (h : Heap m size) (bytes : Bytes)
    (changes : ∀ i, bytes i ≠ m i → Writable h i) : Heap bytes size :=
  rebuild h (initial h) (beforeLists h) (by
    intro w field
    have eq : readLE bytes w.offset w.width = readLE m w.offset w.width := by
      unfold readLE
      congr 1
      apply Vector.ext
      intro j hj
      simp only [Vector.getElem_ofFn]
      apply Classical.byContradiction
      intro no
      rcases changes _ no with fixed|own
      · rcases field with f|⟨b,hb,part⟩
        · have := f.bound
          omega
        · have := part.bound ((initial h).sized _ hb)
          omega
      · have := outside h own field
        omega
    exact eq.trans (before h _ field))

variable {len : Nat} (pick : select m (blockBytes h.top) len = some (want,order,base))
include pick

theorem Live.keep (a : Live h addr count) : Live (allocate h pick) addr count := by
  obtain ⟨b,hb,live,e,l⟩ := a
  exact ⟨b,retained h pick hb live,live,e,l⟩

theorem Slot.keep (a : Slot h addr) : Slot (allocate h pick) addr := by
  rcases a with fixed|live
  · exact .inl fixed
  · exact .inr (live.keep pick)

theorem allocated_live : Live (allocate h pick) (result m len).payload len := by
  obtain ⟨mem,eq,le⟩ := current h pick
  exact ⟨lower base want,mem,rfl,eq,by change headerBytes + len ≤ blockBytes want;omega⟩

theorem Slot.fresh (a : Slot h addr) : addr ≠ (result m len).payload := by
  rw [(current h pick).2.1]
  rcases a with fixed|live
  · omega
  obtain ⟨b,hb,f,e,l⟩ := live
  have c := choose (h := h) pick
  have sep := separate h hb c.found (by rintro rfl;cases f)
  have pos := block_min (h.headers _ c.found).1
  unfold Apart source at sep
  simp only [source] at pos
  dsimp only at sep
  omega

end Quic.SegmentAdd
