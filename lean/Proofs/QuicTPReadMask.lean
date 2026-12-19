import Proofs.QuicTPReadData

namespace Quic.TPRead
open EthLib.Networking.Quic (Varint)

def bit (id : Nat) := 1#64 <<< id

def mask : List Nat → BitVec 64
  | [] => 0
  | i::rest => bit i ||| mask rest

theorem bit_set (i j : Nat) (small : j < 64) :
    (bit i).getLsbD j = decide (j = i) := by
  apply Bool.eq_iff_iff.mpr
  simp [bit,small]
  omega

theorem mask_lookup (xs : List Nat) (j : Nat) (small : j < 64) :
    (mask xs).getLsbD j = decide (j ∈ xs) := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [mask,BitVec.getLsbD_or,bit_set _ _ small,ih]
    simp

theorem test_mask (xs : List Nat) (i : Nat) (known : i ≤ 16) :
    mask xs &&& bit i = 0 ↔ i ∉ xs := by
  have hi : i < 64 := by omega
  constructor
  · intro eq
    have h := congrArg (fun v : BitVec 64 => v.getLsbD i) eq
    simp only [BitVec.getLsbD_and,bit_set _ _ hi,mask_lookup _ _ hi] at h
    simpa using h
  · intro absent
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and,bit_set _ _ hj,mask_lookup _ _ hj]
    by_cases e : j = i <;> simp [e,absent]

theorem set_mask (xs : List Nat) (i : Nat) :
    mask xs ||| bit i = mask (i::xs) := BitVec.or_comm _ _

structure Tracked (p : Pending) : Prop where
  staged : Registered.Staged p
  unique : p.seen.Nodup
  known : ∀ id ∈ p.seen, id ≤ 16
  token : p.token.isSome = true ↔ 2 ∈ p.seen

theorem Tracked.start : Tracked {} :=
  ⟨⟨by simp [Registered.bounded],by simp⟩,by simp,by simp,by simp⟩

theorem accept_seen (c : Context) (p q : Pending) (id : Nat) (v : Wire)
    (known : id ≤ 16) (ok : accept c p id v = some q) :
    id ∉ p.seen ∧ q.seen = id :: p.seen ∧
      q.token = (if id = 2 then some v else p.token) := by
  have unknown : ¬ 16 < id := by omega
  by_cases h : id ∈ p.seen
  · simp [accept,unknown,h,guard] at ok
    contradiction
  refine ⟨h,?_⟩
  simp [accept,unknown,h,guard] at ok
  split at ok
  all_goals try
    split at ok
    · simp at ok
      subst q
      simp
    · contradiction
  cases d : (Varint.decodeList v).toOption with
  | none => simp [d] at ok
  | some x =>
    obtain ⟨n,rest⟩ := x
    cases rest with
    | cons => simp [d] at ok
    | nil =>
      cases k : integer p.limits id n.val with
      | none => simp [d,k] at ok
      | some l =>
        simp [d,k] at ok
        subst q
        simp_all

theorem Tracked.advance {p q : Pending} (h : Tracked p) (c : Context) (id : Nat) (v : Wire)
    (ok : accept c p id v = some q) :
    Tracked q ∧ mask q.seen =
      (if 16 < id then mask p.seen else mask p.seen ||| bit id) := by
  by_cases unknown : 16 < id
  · simp [accept,unknown] at ok
    subst q
    simp [unknown,h]
  have hi : id ≤ 16 := by omega
  obtain ⟨fresh,seen,token⟩ := accept_seen c p q id v hi ok
  refine ⟨⟨Registered.accept_bound c id v h.staged ok,?_,?_,?_⟩,?_⟩
  · rw [seen,List.nodup_cons]; exact ⟨fresh,h.unique⟩
  · rw [seen]
    intro i mem
    rcases List.mem_cons.mp mem with rfl|past
    · exact hi
    · exact h.known i past
  · rw [seen,token]
    by_cases key : id = 2 <;> simp [key,h.token,eq_comm]
  · rw [seen,if_neg unknown,set_mask]

theorem token_test {p : Pending} (h : Tracked p) :
    mask p.seen &&& 4 = 0 ↔ p.token = none := by
  rw [show (4 : BitVec 64) = bit 2 from rfl,test_mask _ _ (by decide),← h.token]
  cases p.token <;> simp

theorem required_ids (c : Context) (p : Pending) :
    complete c p = true ↔ mask p.seen &&& 32768 ≠ 0 ∧
      (c.server = true ∨ (mask p.seen &&& 1 ≠ 0 ∧
        (c.retried = false ∨ mask p.seen &&& 65536 ≠ 0))) := by
  rw [show (32768 : BitVec 64) = bit 15 from rfl,
    show (65536 : BitVec 64) = bit 16 from rfl,
    show (1 : BitVec 64) = bit 0 from rfl]
  simp only [ne_eq,test_mask _ _ (by decide : 15 ≤ 16),
    test_mask _ _ (by decide : 16 ≤ 16),test_mask _ _ (by decide : 0 ≤ 16)]
  simp [complete]

end Quic.TPRead
