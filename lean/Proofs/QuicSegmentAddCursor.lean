import Proofs.QuicSegmentAddFill

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

variable {x : Input} {m : Bytes} {pos anchor n : Nat} {ns : List Nat}

/-- The remaining chain is an untouched suffix of the input. Its predecessor
can already be a newly inserted node. Its link is the only old word that may
be overwritten at the next insertion. -/
structure Cursor (x : Input) (m : Bytes) (pos anchor : Nat) (ns : List Nat) where
  heap : Heap m x.size
  slot : Slot heap anchor
  linkWord : readLE m anchor 8 = StreamDropRx.first ns
  separateLink : anchor ∉ ns
  room : ∀ u ∈ ns, Live heap u (24 + lengthAt x.arena u)
  preserved : ∀ u ∈ ns, ∀ i, u ≤ i → i < u + 24 + lengthAt x.arena u → m i = x.arena i
  chain : ∀ i u, ns[i]? = some u → readLE x.arena u 8 = (ns[i+1]?).getD 0
  nodup : ns.Nodup
  ordered : ∃ lower, Ordered x.arena lower ns
  lo : x.request.start ≤ pos
  hi : pos ≤ x.request.stop
  resultEq : x.output = publish x.request x.data (gaps x.arena x.request.stop ns anchor pos) m

def beginCursor (v : Valid x) :
    Cursor x x.arena x.request.start (StreamDropRx.headField x.request.stream) x.nodes := by
  have align := v.slot.aligned
  have lt := v.slot.beforeHeap
  have outside := v.slot.outsideFixed
  unfold StreamDropRx.streamBytes at lt
  have room : ∀ u ∈ x.nodes, Live v.heap u (24 + lengthAt x.arena u) := by
    intro u hu
    obtain ⟨b,hb,f,e,l⟩ := v.space u hu
    exact ⟨b,hb,f,e,by omega⟩
  refine ⟨v.heap,.inl ?_,v.chain.head,?_,room,fun _ _ _ _ _ => rfl,
    v.chain.links,v.chain.distinct,⟨_,v.ordered⟩,Nat.le_refl _,v.interval,rfl⟩
  · unfold StreamDropRx.headField
    omega
  · intro mem
    have := (room _ mem).bounds.1
    unfold StreamDropRx.headField at this
    omega

theorem Cursor.head (c : Cursor x m pos anchor (n :: ns)) :
    0 < n ∧ n + 24 + lengthAt x.arena n ≤ x.size ∧ n % 8 = 0 ∧
    left x.arena n < right x.arena n ∧ right x.arena n < StreamRead.streamLimit ∧
    readLE m (n+8) 8 = left x.arena n ∧ readLE m (n+16) 8 = lengthAt x.arena n := by
  have b := (c.room n List.mem_cons_self).bounds
  obtain ⟨l,sorted⟩ := c.ordered
  rw [Ordered] at sorted
  refine ⟨by omega,by omega,b.2.2,sorted.2.1,sorted.2.2.1,?_,?_⟩
  · apply sameWord
    intro i lo hi
    exact c.preserved n List.mem_cons_self i (by omega) (by omega)
  · apply sameWord
    intro i lo hi
    exact c.preserved n List.mem_cons_self i (by omega) (by omega)

theorem Cursor.endResult (c : Cursor x m pos anchor ns) (done : x.request.stop ≤ pos) :
    x.output = ⟨m,0⟩ := by
  rw [c.resultEq,gaps_done _ _ _ done,publish]

theorem Cursor.skipGaps (_c : Cursor x m pos anchor (n :: ns))
    (more : pos < x.request.stop) (le : left x.arena n ≤ pos) :
    gaps x.arena x.request.stop (n :: ns) anchor pos =
      gaps x.arena x.request.stop ns n (max pos (right x.arena n)) := by
  rw [gaps,if_pos more]
  dsimp only
  rw [if_neg (Nat.not_lt.mpr le)]

theorem Cursor.coveredEnd (c : Cursor x m pos anchor (n :: ns))
    (more : pos < x.request.stop) (le : left x.arena n ≤ pos)
    (done : x.request.stop ≤ right x.arena n) : x.output = ⟨m,0⟩ := by
  rw [c.resultEq,c.skipGaps more le,gaps_done _ _ _ (by omega),publish]

def Cursor.advance (c : Cursor x m pos anchor (n :: ns))
    (more : pos < x.request.stop) (le : left x.arena n ≤ pos)
    (lt : right x.arena n < x.request.stop) :
    Cursor x m (max pos (right x.arena n)) n ns := by
  have first : readLE x.arena n 8 = StreamDropRx.first ns := by
    have eq := c.chain 0 n rfl
    cases ns <;> exact eq
  have here := c.room n List.mem_cons_self
  have uniq := List.nodup_cons.mp c.nodup
  have lo := c.lo
  refine ⟨c.heap,.inr (here.take (by omega)),?_,uniq.1,
    fun u hu => c.room u (List.mem_cons_of_mem n hu),
    fun u hu => c.preserved u (List.mem_cons_of_mem n hu),
    fun i u get => c.chain (i+1) u get,uniq.2,?_,by omega,by omega,?_⟩
  · refine Eq.trans (sameWord ?_) first
    intro i a b
    exact c.preserved n List.mem_cons_self i a (by omega)
  · obtain ⟨l,sorted⟩ := c.ordered
    rw [Ordered] at sorted
    exact ⟨_,sorted.2.2.2⟩
  · rw [c.resultEq,c.skipGaps more le]

end Quic.SegmentAdd
