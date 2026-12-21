import Proofs.QuicConnTellTransit
import Expected.QuicStreamTellArena

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset blocks_apart)
open Quic.StreamDropRx (readLE_agree)
open Quic.StreamTell.Registered (Matches put)

set_option maxHeartbeats 3000000

variable {m t u : Bytes} {n off : Nat} {a : Block}
    {h : Heap m n} {edit keep : Nat → Prop}

def PermittedEdit (h : Heap m n) (edit keep : Nat → Prop) (i : Nat) : Prop :=
  (fixedBytes ≤ i ∧ i < h.start ∧ edit i) ∨
  ∃ addr c, allocatedBlock h addr = some c ∧ ¬ keep addr ∧
    addr ≤ i ∧ i+headerBytes < addr+blockBytes c.order

def Edits (h : Heap m n) (edit keep : Nat → Prop) (t : Bytes) : Prop :=
  ∀ i < n, ¬ PermittedEdit h edit keep i → t i = m i

theorem Edits.refl (h : Heap m n) (edit keep : Nat → Prop) : Edits h edit keep m :=
  fun _ _ _ => rfl

theorem Edits.view (e : Edits h edit keep t) (view : Matches n u t) : Edits h edit keep u :=
  fun i hi away => (view i hi).trans (e i hi away)

theorem Edits.write (e : Edits h edit keep t) (w : Write)
    (ok : ∀ i, w.offset ≤ i → i < w.offset+w.width → PermittedEdit h edit keep i) :
    Edits h edit keep (w.apply t) := by
  intro i hi away
  exact (if_neg (fun hit => away (ok i hit.1 hit.2)) : w.apply t i = t i).trans (e i hi away)

theorem Edits.word (e : Edits h edit keep t) {d : Nat} (v : BitVec 64)
    (lo : fixedBytes ≤ d) (hi : d+8 ≤ h.start)
    (ok : ∀ i, d ≤ i → i < d+8 → edit i) : Edits h edit keep (put t d v) :=
  e.write ⟨d,8,v.toNat⟩ fun i a b => .inl ⟨Nat.le_trans lo a,Nat.lt_of_lt_of_le b hi,ok i a b⟩

theorem Edits.fixed (e : Edits h edit keep t) {d w : Nat} (fit : d+w ≤ fixedBytes) :
    readLE t d w = readLE m d w := by
  have := h.containsHeap
  apply readLE_agree
  intro j hj
  apply e _ (by omega)
  rintro (bad|⟨addr,c,hit,_,lo,_⟩)
  · omega
  · have pos := (allocatedBlock_spec hit).2.2
    unfold payloadOffset at pos
    omega

theorem Edits.inBlock (e : Edits h edit keep t) {c : Block} (mem : c ∈ h.blocks)
    {d w : Nat} (lo : h.start+c.offset ≤ d) (hi : d+w ≤ h.start+c.offset+blockBytes c.order)
    (protectedPart : d+w ≤ payloadOffset h.start c.offset ∨ c.free = true ∨
      keep (payloadOffset h.start c.offset)) : readLE t d w = readLE m d w := by
  have bound := (h.headers c mem).2.2.2.1
  have := h.containsHeap
  apply readLE_agree
  intro j hj
  apply e _ (by omega)
  rintro (bad|⟨addr,b,hit,away,left,right⟩)
  · omega
  · obtain ⟨member,live,ptr⟩ := allocatedBlock_spec hit
    by_cases eq : c = b
    · subst c
      rcases protectedPart with before|free|safe
      · omega
      · simp [live] at free
      · exact away (ptr.symm ▸ safe)
    · unfold payloadOffset at ptr
      rcases blocks_apart h mem member eq with before|after <;> omega

def Edits.heap (e : Edits h edit keep t) : Heap t n where
  start := h.start
  top := h.top
  blocks := h.blocks
  freeList := h.freeList
  sizeWord := (e.fixed (d := 0) (w := 8) (by decide)).trans h.sizeWord
  startWord := (e.fixed (d := heapOffsetField) (w := 8) (by decide)).trans h.startWord
  size := (e.fixed (d := heapSizeField) (w := 8) (by decide)).trans h.size
  minimum := h.minimum
  maximum := h.maximum
  startAligned := h.startAligned
  containsHeap := h.containsHeap
  uniqueBlock := h.uniqueBlock
  complete := h.complete
  headers c member := by
    obtain ⟨lo,hi,align,within,ord,free⟩ := h.headers c member
    have := block_min lo
    refine ⟨lo,hi,align,within,?_,?_⟩
    · exact (e.inBlock member (d := h.start+c.offset) (w := 4) (by omega) (by omega)
        (.inl (by unfold payloadOffset headerBytes;omega))).trans ord
    · exact (e.inBlock member (d := h.start+c.offset+4) (w := 4) (by omega) (by omega)
        (.inl (by unfold payloadOffset headerBytes;omega))).trans free
  used := (e.fixed (d := heapUsedField) (w := 8) (by decide)).trans h.used
  listed := h.listed
  heads order bound := (e.fixed (head_fits bound)).trans (h.heads order bound)
  links order index off found := by
    have member := (h.listed order).2.2 off (List.mem_of_getElem? found)
    have wide := block_min (h.headers _ member).1
    dsimp only at wide
    exact ⟨(e.inBlock member (d := h.start+off+8) (w := 8) (by dsimp;omega)
      (by dsimp;omega) (.inr (.inl rfl))).trans (h.links order index off found).1,
      (e.inBlock member (d := h.start+off+16) (w := 8) (by dsimp;omega)
      (by dsimp;omega) (.inr (.inl rfl))).trans (h.links order index off found).2⟩

theorem Edits.transit (e : Edits h edit keep t) : Transit h e.heap edit keep [] := by
  refine ⟨rfl,rfl,?_,fun _ _ _ hit => hit,?_⟩
  · intro d w fit safe
    rcases fit with small|⟨_,hi⟩
    · exact e.fixed (Nat.le_trans small (by decide))
    have := h.containsHeap
    apply readLE_agree
    intro i hi'
    apply e _ (by omega)
    rintro (bad|⟨addr,c,hit,_,lo,_⟩)
    · exact safe _ (by omega) (by omega) bad.2.2
    · have pos := (allocatedBlock_spec hit).2.2
      unfold payloadOffset at pos
      omega
  · intro addr c ok hit d w lo hi
    obtain ⟨mem,_,eq⟩ := allocatedBlock_spec hit
    subst addr
    exact e.inBlock mem (by unfold payloadOffset at lo;omega)
      (by unfold payloadOffset at hi;omega) (.inr (.inr ok))

end Quic.ConnTell.Registered
