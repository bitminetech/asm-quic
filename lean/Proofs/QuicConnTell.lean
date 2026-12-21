import Reference.QuicConnTell
import Proofs.QuicStreamTell

namespace Quic.ConnTell

set_option maxHeartbeats 2200000

structure Published (q : Request) (c : Cursor) (r : Report) : Prop where
  count : r.cursor.count = c.count + r.bytes.length
  aligned : r.cursor.count % 8 = 0
  fits : r.cursor.count = c.count ∨ 24 + r.cursor.count + q.reserve ≤ q.extent
  limit : c.peerMax ≤ r.cursor.peerMax ∧ r.cursor.peerMax ≤ 2^60

def attended (xs : List Stream) : Plan → List Stream
  | .connect | .streams => xs
  | _ => []

def Report.retained (r : Report) :=
  (r.visits.filter fun v => !v.2.freed).map Prod.fst

def Report.released (r : Report) :=
  (r.visits.filter fun v => v.2.freed).map Prod.fst

variable {q : Request} {c : Cursor} {xs : List Stream}

theorem connectedSize (addr : q.address.length = 32) (key : q.key.length ≤ 128) :
    (connected q).length = 216 := by
  simp [connected,StreamTell.Notice.le,addr]
  omega

theorem closedSize (q : Request) (k : Bool) : (closed q k).length = 48 := by
  simp [closed,StreamTell.Notice.le]

theorem visitOrder (q : Request) (c : Cursor) (xs : List Stream) :
    (visit q c xs).visits.map Prod.fst = xs.map Stream.index := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [visit,List.map_cons,ih]

theorem order (q : Request) (c : Cursor) (xs : List Stream) :
    (reference q c xs).visits.map Prod.fst = (attended xs (plan q c)).map Stream.index := by
  unfold reference
  cases plan q c <;> simp only [applyPlan,attended,visitOrder,List.map_nil]

theorem once (q : Request) (c : Cursor) (unique : (xs.map Stream.index).Nodup) :
    ((reference q c xs).visits.map Prod.fst).Nodup := by
  rw [order]
  cases plan q c <;> first | exact unique | exact List.nodup_nil

theorem partition (r : Report) (i : Nat) :
    i ∈ r.visits.map Prod.fst ↔ i ∈ r.retained ∨ i ∈ r.released := by
  simp only [Report.retained,Report.released,List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨x,h,e⟩
    cases a : x.2.freed
    · exact .inl ⟨x,⟨h,a⟩,e⟩
    · exact .inr ⟨x,⟨h,a⟩,e⟩
  · rintro (⟨x,⟨h,_⟩,e⟩|⟨x,⟨h,_⟩,e⟩) <;> exact ⟨x,h,e⟩

private theorem uniqueSlot {vs : List (Nat × StreamTell.State)}
    (distinct : (vs.map Prod.fst).Nodup) {x y} (a : x ∈ vs) (b : y ∈ vs)
    (eq : x.1 = y.1) : x = y := by
  induction vs with
  | nil => contradiction
  | cons z rest ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp a with rfl|a <;> rcases List.mem_cons.mp b with h|b
    · exact h.symm
    · exact (distinct.1 (List.mem_map.mpr ⟨_,b,eq.symm⟩)).elim
    · subst y
      exact (distinct.1 (List.mem_map.mpr ⟨_,a,eq⟩)).elim
    · exact ih distinct.2 a b

theorem disjoint (r : Report) (unique : (r.visits.map Prod.fst).Nodup)
    (i : Nat) (a : i ∈ r.retained) : i ∉ r.released := by
  intro b
  simp only [Report.retained,Report.released,List.mem_map,List.mem_filter,Bool.not_eq_true'] at a b
  obtain ⟨x,⟨hx,h⟩,ex⟩ := a
  obtain ⟨y,⟨hy,k⟩,ey⟩ := b
  have eq := uniqueSlot unique hx hy (ex.trans ey.symm)
  subst y
  simp [h] at k

theorem visitBound (q : Request) (c : Cursor) (xs : List Stream)
    (aligned : c.count % 8 = 0) (limit : c.peerMax ≤ 2^60) : Published q c (visit q c xs) := by
  induction xs generalizing c with
  | nil => exact ⟨rfl,aligned,.inl rfl,Nat.le_refl _,limit⟩
  | cons x xs ih =>
    let out := StreamTell.reference (call q x) (prepare c x)
    have step : StreamTell.Preserved (call q x) (prepare c x) out :=
      StreamTell.conservation _ _ aligned limit rfl rfl
    have tail := ih (advance out) step.aligned step.limit.2
    refine ⟨?_,tail.aligned,?_,Nat.le_trans step.limit.1 tail.limit.1,tail.limit.2⟩
    · change (visit q (advance out) xs).cursor.count =
        c.count + (StreamTell.encoded (call q x) out ++ (visit q (advance out) xs).bytes).length
      rw [tail.count,List.length_append,← Nat.add_assoc]
      exact congrArg (· + _) step.count
    · rcases tail.fits with same|ok
      · change (visit q (advance out) xs).cursor.count = c.count ∨
          24 + (visit q (advance out) xs).cursor.count + q.reserve ≤ q.extent
        rw [same]
        exact step.fits
      · exact .inr ok

theorem planSize : (plan q c = .connect → 216 ≤ room q c) ∧
    (∀ k, plan q c = .finish k → 48 ≤ room q c) := by
  unfold plan
  constructor
  · intro h
    split at h <;> split at h
    · contradiction
    · split at h <;> first | contradiction | omega
    · contradiction
    · split at h
      · contradiction
      split at h <;> contradiction
  · intro k h
    split at h <;> split at h
    · contradiction
    · split at h <;> contradiction
    · contradiction
    · split at h
      · contradiction
      split at h <;> first | contradiction | assumption

theorem conservation (q : Request) (c : Cursor) (xs : List Stream)
    (addr : q.address.length = 32) (key : q.key.length ≤ 128)
    (aligned : c.count % 8 = 0) (limit : c.peerMax ≤ 2^60) :
    Published q c (reference q c xs) := by
  unfold reference
  cases h : plan q c with
  | idle | silent => exact ⟨rfl,aligned,.inl rfl,Nat.le_refl _,limit⟩
  | streams => exact visitBound q c xs aligned limit
  | finish k =>
    have fit := planSize.2 k h
    simp only [room,Room.available] at fit
    refine ⟨?_,?_,.inr ?_,Nat.le_refl _,limit⟩
    all_goals simp only [applyPlan,closedSize] <;> omega
  | connect =>
    have fit := planSize.1 h
    simp only [room,Room.available] at fit
    have tail := visitBound q (announce c) xs (by simp only [announce];omega) limit
    refine ⟨?_,tail.aligned,?_,tail.limit⟩
    · simp only [applyPlan,List.length_append,connectedSize addr key,tail.count,show (announce c).count = c.count + 216 from rfl,Nat.add_assoc]
    · rcases tail.fits with eq|ok
      · right
        simp only [applyPlan,eq,show (announce c).count = c.count + 216 from rfl]
        omega
      · exact .inr ok

end Quic.ConnTell
