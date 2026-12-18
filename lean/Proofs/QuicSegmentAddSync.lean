import Proofs.QuicSegmentAddWalk

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

variable {x y : Input} {m t : Bytes} {pos anchor n r : Nat} {ns : List Nat} {g : Gap}

def Joint (x y : Input) (m t : Bytes) (pos anchor : Nat) (ns : List Nat) :=
  ∃ ms, Walk x m pos anchor ns ms ∧ Walk y t pos anchor ns ms

def Smaller (x y : Input) (r : Nat) :=
  ∀ {m t pos anchor ns} (c : Cursor x m pos anchor ns) (d : Cursor y t pos anchor ns),
    Sync x y ns → HeapMatch c.heap d.heap → remaining x ns anchor pos < r →
    Joint x y m t pos anchor ns

attribute [local irreducible] readLE select choiceInfo

theorem syncInsert (sx : x.size ≤ 2^64) (sy : y.size ≤ 2^64)
    (c : Cursor x m g.start g.link ns) (d : Cursor y t g.start g.link ns)
    (sync : Sync x y ns) (h : HeapMatch c.heap d.heap)
    (ready : Opening x ns g) (ih : Smaller x y (remaining x ns g.link g.start)) :
    Joint x y m t g.start g.link ns := by
  have other := ready.sync sync
  have edge : nextStart x ns = nextStart y ns := by
    cases ns with
    | nil => rfl
    | cons n ns => exact (sync.intervals n List.mem_cons_self).1
  obtain ⟨key,node⟩ := h.choice g
  by_cases empty : g.freshNode m = 0
  · refine ⟨_,.exhausted ready empty,?_⟩
    rw [edge,key]
    exact .exhausted other (node.symm.trans empty)
  have success : g.freshNode t ≠ 0 := node ▸ empty
  obtain ⟨want,order,base,pick⟩ := c.selected empty
  have pick' : select t (blockBytes d.heap.top) g.requested = some (want,order,base) := by
    have eq := congrArg ChoiceInfo.pick key
    unfold choiceInfo at eq
    dsimp only at eq
    rw [c.heap.size,d.heap.size] at eq
    exact eq.symm.trans pick
  have p := ready.pending c
  have q := other.pending d
  have step := HeapMatch.insert c d h p q sx sy pick pick'
  have tail : ∃ ms, Walk x (g.after x.request x.data m) g.stop (g.freshNode m) ns ms ∧
      Walk y (g.after y.request y.data t) g.stop (g.freshNode t) ns ms := by
    have dec := p.decreases (g.freshNode m)
    have pair : ∀ {u v : Nat} (l : Cursor x (g.after x.request x.data m) g.stop u ns)
        (k : Cursor y (g.after y.request y.data t) g.stop v ns),
        u = v → HeapMatch l.heap k.heap → remaining x ns u g.stop < remaining x ns g.link g.start →
        ∃ ms, Walk x (g.after x.request x.data m) g.stop u ns ms ∧
          Walk y (g.after y.request y.data t) g.stop v ns ms := by
      intro u v l k eq hk lt
      subst v
      exact ih l k sync hk lt
    exact pair _ _ node step (by omega)
  obtain ⟨ms,tx,ty⟩ := tail
  refine ⟨_,.inserted ready empty tx,?_⟩
  rw [edge,key,node]
  exact .inserted other success ty

theorem syncWalk (sx : x.size ≤ 2^64) (sy : y.size ≤ 2^64) (r : Nat) :
    Smaller x y r := by
  induction r with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ below
    omega
  | succ r ih =>
    intro m t pos anchor ns c d sync h below
    have stop := congrArg Request.stop sync.request
    by_cases more : pos < x.request.stop
    · have recurse : Smaller x y (remaining x ns anchor pos) := by
        intro m t p a ns c d sy hm lt
        exact ih c d sy hm (by omega)
      cases ns with
      | nil =>
        exact syncInsert (g := ⟨anchor,0,pos,x.request.stop⟩) sx sy c d sync h
          (.last more) recurse
      | cons n ns =>
        by_cases gap : pos < left x.arena n
        · exact syncInsert (g := ⟨anchor,n,pos,min x.request.stop (left x.arena n)⟩)
            sx sy c d sync h (.before more gap) recurse
        have le := Nat.le_of_not_lt gap
        have info := sync.intervals n List.mem_cons_self
        have edge : right x.arena n = right y.arena n := by
          unfold right
          rw [info.1,info.2]
        by_cases lt : right x.arena n < x.request.stop
        · have smaller := c.decreases more le
          have sub : Sync x y ns := ⟨sync.request,
            fun u hu => sync.intervals u (List.mem_cons_of_mem n hu)⟩
          have next : ∀ {p q} (l : Cursor x m p n ns) (k : Cursor y t q n ns),
              p = q → HeapMatch l.heap k.heap → remaining x ns n p < r → Joint x y m t p n ns := by
            intro p q l k eq pair dec
            subst q
            exact ih l k sub pair dec
          obtain ⟨ms,u,v⟩ := next (c.advance more le lt)
            (d.advance (by omega) (by omega) (by omega)) (by rw [edge]) h (by omega)
          refine ⟨_,.skip more le lt u,?_⟩
          rw [edge] at v ⊢
          exact .skip (by omega) (by omega) (by omega) v
        · exact ⟨_,.covered more le (by omega),.covered (by omega) (by omega) (by omega)⟩
    · exact ⟨_,.finish (by omega),.finish (by omega)⟩

def Plan (x : Input) (ms : List Move) :=
  Walk x x.arena x.request.start (StreamDropRx.headField x.request.stream) x.nodes ms

theorem Public.common (h : Public x y) (sx : x.size ≤ 2^64) (sy : y.size ≤ 2^64) :
    ∃ ms, Plan x ms ∧ Plan y ms := by
  obtain ⟨v,w,matchH⟩ := h.allocator
  have sync : Sync x y x.nodes := ⟨h.request,h.intervals⟩
  have pair : ∀ {p q a b ns ts} (c : Cursor x x.arena p a ns)
      (d : Cursor y y.arena q b ts), p = q → a = b → ns = ts →
      Sync x y ns → HeapMatch c.heap d.heap →
      ∃ ms, Walk x x.arena p a ns ms ∧ Walk y y.arena q b ts ms := by
    intro p q a b ns ts c d peq ae neq s heap
    subst q b ts
    exact syncWalk sx sy (remaining x ns a p + 1) c d s heap (Nat.lt_succ_self _)
  exact pair (beginCursor v) (beginCursor w) (by rw [h.request]) (by rw [h.request])
    h.nodes sync matchH

theorem Valid.plan (v : Valid x) (size : x.size ≤ 2^64) : ∃ ms, Plan x ms := by
  have self : Public x x :=
    ⟨rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,v,v,rfl,rfl,rfl⟩
  obtain ⟨ms,a,_⟩ := self.common size size
  exact ⟨ms,a⟩

end Quic.SegmentAdd
