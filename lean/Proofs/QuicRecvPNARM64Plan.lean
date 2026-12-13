import Proofs.QuicRecvPNARM64Walk
import Proofs.QuicRecvPNReference

namespace Quic.RecvPN.ARM64

open Arm64

def rangeWords (r : Range) : Word × Word := (BitVec.ofNat 64 r.lo, BitVec.ofNat 64 r.hi)

def fromPlan (pn : Nat) (ranges : List Range) : Nat × WalkAction → Update
  | (i, .lower) =>
    match ranges[i + 1]? with
    | some next => if next.hi + 1 = pn then .bridge i else .lower i
    | none => .lower i
  | (i, .raise) => .raise i
  | (_, .duplicate) => .duplicate
  | (i, _) => .insert i

private theorem fromTail (pn : Nat) (r : Range) (rest : List Range) (j : Nat) (k : WalkAction) :
    fromPlan pn (r :: rest) (j + 1, k) = (fromPlan pn rest (j, k)).next := by
  cases k <;> simp [fromPlan, Update.next]
  cases rest[j + 1]? with
  | none => rfl
  | some next => by_cases close : next.hi + 1 = pn <;> simp [close]

private theorem wordOfNat (a : Nat) (small : a < 2^64) :
    (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem belowWord (p a : Nat) (pp : p < pnLimit) (aa : a < pnLimit) (below : p < a) :
    BitVec.ofNat 64 p = BitVec.ofNat 64 a - 1 ↔ p + 1 = a := by
  have hp : p < 2^64 := by unfold pnLimit at pp; omega
  have ha : a < 2^64 := by unfold pnLimit at aa; omega
  have one : (1#64).toNat = 1 := rfl
  have h1 : (1#64).toNat ≤ (BitVec.ofNat 64 a).toNat := by rw [wordOfNat a ha, one]; omega
  constructor
  · intro h
    have n := congrArg BitVec.toNat h
    change (BitVec.ofNat 64 p).toNat = (BitVec.ofNat 64 a - 1#64).toNat at n
    rw [wordOfNat p hp, BitVec.toNat_sub_of_le h1, wordOfNat a ha, one] at n
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 p).toNat = (BitVec.ofNat 64 a - 1#64).toNat
    rw [wordOfNat p hp, BitVec.toNat_sub_of_le h1, wordOfNat a ha, one]
    omega

private theorem aboveWord (p a : Nat) (pp : p < pnLimit) (aa : a < pnLimit) :
    BitVec.ofNat 64 p = BitVec.ofNat 64 a + 1 ↔ a + 1 = p := by
  have hp : p < 2^64 := by unfold pnLimit at pp; omega
  have ha : a < 2^64 := by unfold pnLimit at aa; omega
  have ha1 : a + 1 < 2^64 := by unfold pnLimit at aa; omega
  have h1 : BitVec.ofNat 64 a + (1 : Word) = BitVec.ofNat 64 (a + 1) := by
    rw [BitVec.ofNat_add]
    rfl
  rw [h1]
  constructor
  · intro h
    have n := congrArg BitVec.toNat h
    rw [wordOfNat p hp, wordOfNat _ ha1] at n
    exact n.symm
  · intro h
    rw [h]

private theorem planShift (packet : Word) (pairs : List (Word × Word)) (i : Nat) :
    walkPlan packet (i+1) pairs = ((walkPlan packet i pairs).1 + 1, (walkPlan packet i pairs).2) := by
  induction pairs generalizing i with
  | nil => rfl
  | cons pair rest ih =>
    cases pair
    simp only [walkPlan]
    split
    · exact ih (i + 1)
    · rfl

theorem planAgrees (pn : Nat) (pnBound : pn < pnLimit)
    (ranges : List Range) (rangesOK : Canonical ranges) :
    fromPlan pn ranges (walkPlan (BitVec.ofNat 64 pn) 0 (ranges.map rangeWords)) = select pn ranges := by
  induction ranges with
  | nil => rfl
  | cons r rest ih =>
    have here := rangesOK.1 r List.mem_cons_self
    have tailOK : Canonical rest :=
      ⟨fun x hx => rangesOK.1 x (List.mem_cons_of_mem r hx), (List.pairwise_cons.mp rangesOK.2).2⟩
    have pp : pn < 2^64 := by unfold pnLimit at pnBound; omega
    have hlo : r.lo < pnLimit := by omega
    have hlo' : r.lo < 2^64 := by unfold pnLimit at hlo; omega
    have hhi : r.hi < 2^64 := by have b := here.2; unfold pnLimit at b; omega
    simp only [List.map_cons, rangeWords, walkPlan, walkAction, wordOfNat _ pp,
      wordOfNat _ hlo', wordOfNat _ hhi, select]
    by_cases above : r.hi < pn
    · rw [if_pos above, if_pos above]
      have same := aboveWord pn r.hi pnBound here.2
      by_cases adjacent : r.hi + 1 = pn
      · rw [if_pos (same.mpr adjacent), if_pos adjacent]
        rfl
      · rw [if_neg (fun close => adjacent (same.mp close)), if_neg adjacent]
        rfl
    · rw [if_neg above, if_neg above]
      by_cases inside : r.lo ≤ pn
      · rw [if_pos inside, if_pos inside]
        rfl
      · rw [if_neg inside, if_neg inside]
        have same := belowWord pn r.lo pnBound hlo (by omega)
        by_cases adjacent : pn + 1 = r.lo
        · rw [if_pos (same.mpr adjacent), if_pos adjacent]
          cases rest <;> rfl
        · rw [if_neg (fun close => adjacent (same.mp close)), if_neg adjacent, if_pos rfl, planShift]
          cases h : walkPlan (BitVec.ofNat 64 pn) 0 (List.map rangeWords rest) with
          | mk j k =>
            rw [fromTail, ← h, ih tailOK]

end Quic.RecvPN.ARM64
