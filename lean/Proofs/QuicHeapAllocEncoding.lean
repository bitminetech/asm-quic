import Proofs.QuicHeapAllocFields

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

variable {h : Heap mem extent} {w : Write} {start : Nat} {lists : Nat → List Nat}

def Encoding (m : Bytes) (extent start top : Nat) (bs : List Block) (lists : Nat → List Nat) :=
  ∀ w, Field extent start top bs lists w → reads m w

theorem before (h : Heap mem extent) : Encoding mem extent h.start h.top h.blocks h.freeList := by
  rintro w (fixed|⟨b,hb,part⟩)
  · cases fixed with
    | size => exact h.sizeWord
    | heap => exact h.startWord
    | len => exact h.size
    | bytes => exact h.used
    | head j hj => exact h.heads _ hj
  · cases part with
    | level => exact (h.headers _ hb).2.2.2.2.1
    | flag => exact (h.headers _ hb).2.2.2.2.2
    | next i found _ => exact (h.links _ _ _ found).1
    | prev i found _ => exact (h.links _ _ _ found).2

def Lists (bs : List Block) (lists : Nat → List Nat) :=
  ∀ j, (lists j).Nodup ∧ ∀ p, source p j ∈ bs ↔ p ∈ lists j

theorem beforeLists (h : Heap mem extent) : Lists h.blocks h.freeList := fun j =>
  ⟨(h.listed j).1,fun p => ⟨fun m => (h.listed j).2.1 _ m rfl rfl,(h.listed j).2.2 p⟩⟩

def rebuild (h : Heap mem extent) {m : Bytes} (p : Partition h.top bs) (index : Lists bs lists)
    (encoded : Encoding m extent h.start h.top bs lists) : Heap m extent where
  start := h.start
  top := h.top
  blocks := bs
  freeList := lists
  sizeWord := by have e := encoded _ (.inl .size);exact e
  startWord := by have e := encoded _ (.inl .heap);exact e
  size := by have e := encoded _ (.inl .len);exact e
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := p.nodup
  complete i hi := by
    obtain ⟨b,hb,hit⟩ := p.full i hi
    exact ⟨b,hb,hit,fun c hc other => p.only hc hb other hit⟩
  headers b hb := by
    obtain ⟨lo,hi,al,fit⟩ := p.sized _ hb
    have level := encoded _ (.inr ⟨b,hb,.level⟩)
    have flag := encoded _ (.inr ⟨b,hb,.flag⟩)
    exact ⟨lo,hi,al,fit,level,flag⟩
  used := by have e := encoded _ (.inl .bytes);exact e
  listed j := by
    refine ⟨(index _).1,?_,fun a ha => ((index _).2 _).mpr ha⟩
    rintro ⟨a,k,f⟩ hb free eq
    change f = true at free
    change k = j at eq
    subst f k
    exact ((index j).2 _).mp hb
  heads j hj := by have e := encoded _ (.inl (.head _ hj));exact e
  links j i a found := by
    have hb := ((index j).2 a).mpr (List.mem_of_getElem? found)
    have a := encoded _ (.inr ⟨_,hb,.next i found rfl⟩)
    have b := encoded _ (.inr ⟨_,hb,.prev i found rfl⟩)
    exact ⟨a,b⟩

theorem preserve {ws : List Write} (h : Heap mem extent) (p : Partition h.top bs)
    (index : Lists bs lists)
    (writes : ∀ x ∈ ws, Field extent h.start h.top bs lists x ∧
      (x.width = 4 ∨ x.width = 8) ∧ x.value < 2^(8*x.width))
    (covers : ∀ x, Field extent h.start h.top bs lists x → reads mem x ∨ x ∈ ws) :
    Encoding (run mem ws) extent h.start h.top bs lists := by
  intro w field
  exact maintained mem (fun _ hx => (writes _ hx).2)
    (fun _ hx => compatible p (fun j => (index j).1) h.containsHeap.1 field (writes _ hx).1)
    (covers _ field)

end Quic.HeapAlloc.Carve
