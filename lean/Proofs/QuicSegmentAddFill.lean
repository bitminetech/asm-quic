import Proofs.QuicSegmentAddSpace

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

variable {m data : Bytes} {size node i n addr count : Nat} {h : Heap m size}
    {q : Request} {g : Gap}

theorem sameWord {a b : Bytes} (eq : ∀ i, addr ≤ i → i < addr + 8 → a i = b i) :
    readLE a addr 8 = readLE b addr 8 := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  apply eq <;> omega

theorem Gap.frame (lo : i < g.link ∨ g.link + 8 ≤ i)
    (hi : i < node ∨ node + g.requested ≤ i) :
    g.fill q data node m i = m i := by
  unfold requested at hi
  unfold fill headers Write.apply
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

theorem Gap.next (sep : g.link + 8 ≤ node ∨ node + g.requested ≤ g.link)
    (fits : g.successor < 2^64) :
    readLE (g.fill q data node m) node 8 = g.successor := by
  refine Eq.trans (sameWord (b := (Write.mk node 8 g.successor).apply m) ?_)
    (readWritten m _ (.inr rfl) fits)
  intro i lo hi
  unfold requested at sep
  unfold fill headers Write.apply
  dsimp only
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def extend (linkOK : Slot h g.link) (room : Live h node g.requested)
    (q : Request) (data : Bytes) : Heap (g.fill q data node m) size :=
  rewriteArena h _ (by
    intro i changed
    by_cases atLink : g.link ≤ i ∧ i < g.link + 8
    · exact linkOK.writable atLink.1 atLink.2
    by_cases atNode : node ≤ i ∧ i < node + g.requested
    · exact .inr (room.owns atNode.1 atNode.2)
    exact False.elim (changed (Gap.frame (by omega) (by omega))))

variable {base want order : Nat}

def Gap.freshNode (g : Gap) (m : Bytes) := (result m g.requested).payload
def Gap.after (g : Gap) (q : Request) (data m : Bytes) :=
  g.fill q data (g.freshNode m) ((result m g.requested).after m)

variable (pick : select m (blockBytes h.top) g.requested = some (want,order,base))
    (linkOK : Slot h g.link)

def insertHeap (pick : select m (blockBytes h.top) g.requested = some (want,order,base))
    (linkOK : Slot h g.link) (q : Request) (data : Bytes) :
    Heap (g.after q data m) size :=
  extend (linkOK.keep pick) (allocated_live pick) q data

include pick linkOK

theorem insert_live : Live (insertHeap pick linkOK q data) (g.freshNode m) g.requested :=
  allocated_live pick

theorem insert_keep (live : Live h n count) :
    Live (insertHeap pick linkOK q data) n count :=
  live.keep pick

theorem insert_next (fits : g.successor < 2^64) :
    readLE (g.after q data m) (g.freshNode m) 8 = g.successor :=
  Gap.next ((linkOK.keep pick).apart (allocated_live pick) (linkOK.fresh pick)) fits

theorem insert_frame (live : Live h n count) (len : 8 ≤ count)
    (ne : g.link ≠ n) (lo : n ≤ i) (hi : i < n + count) :
    g.after q data m i = m i := by
  have a := linkOK.apart live ne
  have s : Slot h n := .inr (live.take len)
  have sep : n + count ≤ g.freshNode m ∨ g.freshNode m + g.requested ≤ n := by
    obtain ⟨u,hu,_,ea,la⟩ := live.keep pick
    obtain ⟨v,hv,_,eb,lb⟩ := allocated_live pick
    have diff := s.fresh pick
    have pair := separate (allocate h pick) hu hv (by rintro rfl;omega)
    unfold Apart at pair
    unfold Gap.freshNode
    omega
  unfold Gap.after
  rw [Gap.frame (by omega) (by omega)]
  exact payloadKept h pick (live.owns lo hi)

end Quic.SegmentAdd
