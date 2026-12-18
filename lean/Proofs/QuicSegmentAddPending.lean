import Proofs.QuicSegmentAddCursor

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

variable {x : Input} {m : Bytes} {pos anchor n : Nat} {ns : List Nat} {g : Gap}

structure Pending (x : Input) (ns : List Nat) (g : Gap) : Prop where
  successor : g.successor = StreamDropRx.first ns
  nonempty : g.start < g.stop
  stop : g.stop ≤ x.request.stop
  split : ∀ next, gaps x.arena x.request.stop ns g.link g.start =
    g :: gaps x.arena x.request.stop ns next g.stop

theorem pendingLast (more : pos < x.request.stop) :
    Pending x [] ⟨anchor,0,pos,x.request.stop⟩ := by
  refine ⟨rfl,more,Nat.le_refl _,?_⟩
  intro next
  simp [gaps,more]

theorem Cursor.pendingBefore (c : Cursor x m pos anchor (n :: ns))
    (more : pos < x.request.stop) (lt : pos < left x.arena n) :
    Pending x (n :: ns) ⟨anchor,n,pos,min x.request.stop (left x.arena n)⟩ := by
  refine ⟨rfl,by dsimp;omega,by dsimp;omega,?_⟩
  intro next
  have le := c.head.2.2.2.1
  dsimp only
  rw [gaps,if_pos more]
  dsimp only
  rw [if_pos lt,Nat.max_eq_right (by omega : pos ≤ right x.arena n)]
  congr 1
  by_cases ends : x.request.stop ≤ left x.arena n
  · rw [gaps_done _ _ _ (by omega : x.request.stop ≤ right x.arena n),
        gaps_done _ _ _ (by omega)]
  · rw [Nat.min_eq_right (by omega : left x.arena n ≤ x.request.stop),
        gaps,if_pos (by omega : left x.arena n < x.request.stop)]
    dsimp only
    rw [if_neg (by omega),Nat.max_eq_right (by omega)]

theorem Cursor.exhausted (c : Cursor x m g.start g.link ns) (p : Pending x ns g)
    (empty : g.freshNode m = 0) : x.output = ⟨m,1⟩ := by
  unfold Gap.freshNode at empty
  rw [c.resultEq,p.split 0,publish]
  rw [if_pos empty]

theorem Cursor.firstFits (c : Cursor x m pos anchor ns) (size : x.size ≤ 2^64) :
    StreamDropRx.first ns < 2^64 := by
  cases ns with
  | nil => exact Nat.zero_lt_succ _
  | cons n ns =>
    have := c.head.2.1
    change n < 2^64
    omega

variable {base order want : Nat}

def Cursor.insert (c : Cursor x m g.start g.link ns) (p : Pending x ns g)
    (size : x.size ≤ 2^64)
    (pick : select m (blockBytes c.heap.top) g.requested = some (want,order,base)) :
    Cursor x (g.after x.request x.data m) g.stop (g.freshNode m) ns := by
  have live := insert_live (q := x.request) (data := x.data) pick c.slot
  have len : 8 ≤ g.requested := by unfold Gap.requested;omega
  have fits : g.successor < 2^64 := by rw [p.successor];exact c.firstFits size
  have lo := c.lo
  have gt := p.nonempty
  refine ⟨insertHeap pick c.slot x.request x.data,.inr (live.take len),
    (insert_next pick c.slot fits).trans p.successor,?_,?_,?_,c.chain,c.nodup,c.ordered,
    by omega,p.stop,?_⟩
  · intro mem
    have old : Slot c.heap (g.freshNode m) := .inr ((c.room _ mem).take (by omega))
    exact old.fresh pick rfl
  · intro u hu
    exact insert_keep pick c.slot (c.room _ hu)
  · intro u hu i a b
    have diff : g.link ≠ u := by rintro rfl; exact c.separateLink hu
    have kept := insert_frame (q := x.request) (data := x.data) pick c.slot (c.room u hu)
      (by omega) diff a (by omega : i < u + (24 + lengthAt x.arena u))
    exact kept.trans (c.preserved u hu i a b)
  · have ne := live.bounds.1
    have ne' : (result m g.requested).payload ≠ 0 := by
      change g.freshNode m ≠ 0
      omega
    rw [c.resultEq,p.split (g.freshNode m),publish]
    rw [if_neg ne']
    rfl

theorem Cursor.selected (c : Cursor x m g.start g.link ns) (ok : g.freshNode m ≠ 0) :
    ∃ want order base, select m (blockBytes c.heap.top) g.requested = some (want,order,base) := by
  cases e : select m (blockBytes c.heap.top) g.requested with
  | none =>
    exfalso
    apply ok
    unfold Gap.freshNode result
    rw [c.heap.size,e]
  | some sel =>
    obtain ⟨w,o,b⟩ := sel
    exact ⟨w,o,b,rfl⟩

end Quic.SegmentAdd
