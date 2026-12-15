import Proofs.QuicHeapAllocCoverage

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

variable {h : Heap mem extent} {m : Bytes} {a : Nat}

/-- The allocator's state can be passed to another heap operation even if the
selected free buddy was larger than requested and had to be split. -/
def allocate (h : Heap mem extent)
    (pick : select mem (blockBytes h.top) n = some (want,order,base)) :
    Heap ((result mem n).after mem) extent :=
  let ch := choose (h := h) pick
  rebuild h (replace h ch.found ch.lo ch.le) (listed ch) (by rw [ch.resultEq pick];exact ch.after)

theorem current (h : Heap mem extent)
    (pick : select mem (blockBytes h.top) n = some (want,order,base)) :
    lower base want ∈ (allocate h pick).blocks ∧
    (result mem n).payload = h.start + base + headerBytes ∧
    n + headerBytes ≤ blockBytes want := by
  have ch := choose (h := h) pick
  exact ⟨List.mem_cons_self,by rw [ch.resultEq pick],(request_some (selection_bounds pick).1).2.2.1⟩

theorem retained (h : Heap mem extent)
    (pick : select mem (blockBytes h.top) n = some (want,order,base))
    (hb : b ∈ h.blocks) (live : b.free = false) : b ∈ (allocate h pick).blocks := by
  have diff : b ≠ source base order := by rintro rfl;cases live
  exact List.mem_cons_of_mem _ (List.mem_append_right _ ((List.mem_erase_of_ne diff).mpr hb))

def Payload (start : Nat) (b : Block) (a : Nat) :=
  start + b.offset + headerBytes ≤ a ∧ a < start + b.offset + blockBytes b.order

def Owned (h : Heap mem extent) (a : Nat) :=
  ∃ b ∈ h.blocks, b.free = false ∧ Payload h.start b a

theorem outside (h : Heap mem extent) (own : Owned h a) {x : Write}
    (field : Field extent h.start h.top h.blocks h.freeList x) :
    a < x.offset ∨ x.offset+x.width ≤ a := by
  obtain ⟨b,hb,live,inside⟩ := own
  unfold Payload headerBytes at inside
  rcases field with fixed|⟨c,hc,part⟩
  · have := fixed.bound
    have := h.containsHeap.1
    omega
  · by_cases eq : b = c
    · subst c
      cases part with
      | level | flag => simp only;omega
      | next _ _ free | prev _ _ free => rw [free] at live;cases live
    have := part.bound ((initial h).sized _ hc)
    have sep := separate h hb hc eq
    unfold Apart at sep
    omega

theorem payloadKept (h : Heap mem extent)
    (pick : select mem (blockBytes h.top) n = some (want,order,base))
    (own : Owned h a) : (result mem n).after mem a = mem a := by
  have below : Owned (allocate h pick) a := by
    obtain ⟨b,hb,live,val⟩ := own
    exact ⟨b,retained h pick hb live,live,val⟩
  apply writes_frame
  intro w hw
  have ch := choose (h := h) pick
  rw [ch.resultEq pick] at hw
  exact outside _ below (writesValid ch hw).1

theorem unchanged (h : Heap mem extent)
    (pick : select mem (blockBytes h.top) n = some (want,order,base))
    (lo : fixedBytes ≤ a) (hi : a < h.start) : (result mem n).after mem a = mem a := by
  apply writes_frame
  intro w hw
  have ch := choose (h := h) pick
  rw [ch.resultEq pick] at hw
  rcases (writesValid ch hw).1 with f|⟨b,hb,part⟩
  · exact .inr (Nat.le_trans f.bound lo)
  · exact .inl (by
      have := part.bound ((replace h ch.found ch.lo ch.le).sized b hb)
      omega)

/-- Payload publication preserves all fields needed by a subsequent free.
The range is given bytewise so in-place copies and separate allocations
are both covered. -/
def updatePayload (h : Heap mem extent) (m : Bytes) (changes : ∀ i, m i ≠ mem i → Owned h i) :
    Heap m extent :=
  rebuild h (initial h) (beforeLists h) (by
    intro w field
    have eq : readLE m w.offset w.width = readLE mem w.offset w.width := by
      unfold readLE
      congr 1
      apply Vector.ext
      intro j hj
      simp only [Vector.getElem_ofFn]
      apply Classical.byContradiction
      intro no
      have := outside h (changes _ no) field
      omega
    exact eq.trans (before h _ field))

end Quic.HeapAlloc.Carve
