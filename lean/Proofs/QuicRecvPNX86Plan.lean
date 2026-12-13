import Proofs.QuicRecvPNX86SourceBytes

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def offsetUpdate (i : Nat) : Update → Update
  | .duplicate => .duplicate
  | .insert j => .insert (i+j)
  | .lower j => .lower (i+j)
  | .raise j => .raise (i+j)
  | .bridge j => .bridge (i+j)

theorem offsetNext (j : Nat) (u : Update) : offsetUpdate j u.next = offsetUpdate (j+1) u := by
  cases u <;> simp [offsetUpdate, Update.next, Nat.add_right_comm, Nat.add_assoc]

theorem successorWord (value pn : Word) (hi : value.toNat < pnLimit) :
    value + (1 : Word) = pn ↔ value.toNat + 1 = pn.toNat := by
  have max : value.toNat + 1 < 2^64 := by unfold pnLimit at hi; omega
  rw [BitVec.toNat_eq (x := value + (1 : Word)), BitVec.toNat_add]
  change (value.toNat+1) % 2^64 = pn.toNat ↔ _
  rw [Nat.mod_eq_of_lt max]

theorem predecessorWord (pn lo : Word) (lt : pn.toNat < lo.toNat) :
    pn = lo - (1 : Word) ↔ pn.toNat + 1 = lo.toNat := by
  have bound : (1#64).toNat ≤ lo.toNat := by change 1 ≤ lo.toNat; omega
  change pn = lo - 1#64 ↔ _
  rw [BitVec.toNat_eq (x := pn), BitVec.toNat_sub_of_le bound]
  change (pn.toNat = lo.toNat-1) ↔ _
  omega

theorem selectFrom {g : Guest} (rs : List Range) :
    ∀ i, i + rs.length = (machineCount g).toNat →
      Canonical rs →
      (∀ (j : Nat) (hj : j < rs.length),
        rs[j].lo = (lowerWord g (i+j)).toNat ∧ rs[j].hi = (upperWord g (i+j)).toNat) →
      (let route := select g i rs.length
       actionAt g route.1 route.2) = offsetUpdate i (Quic.RecvPN.select (machinePacket g).toNat rs) := by
  let pn := (machinePacket g).toNat
  induction rs with
  | nil =>
    intro i _ _ _
    simp [select, actionAt, offsetUpdate, Quic.RecvPN.select]
  | cons r rest ih =>
    intro i length canonical words
    have first := words 0 (by simp)
    have lo : r.lo = (lowerWord g i).toNat := by simpa using first.1
    have hi : r.hi = (upperWord g i).toNat := by simpa using first.2
    have interval := canonical.1 r List.mem_cons_self
    have bound : (upperWord g i).toNat < pnLimit := by rw [← hi]; exact interval.2
    have high := successorWord (upperWord g i) (machinePacket g) bound
    change i+(rest.length+1) = (machineCount g).toNat at length
    simp only [List.length_cons, select, classifyExit, Quic.RecvPN.select]
    by_cases above : (upperWord g i).toNat < (machinePacket g).toNat
    · have href : r.hi < pn := by rw [hi]; exact above
      rw [if_pos above, if_pos href]
      by_cases adj : r.hi + 1 = pn
      · have word : machinePacket g = upperWord g i + 1 := by
          exact (high.mpr (by rw [← hi]; exact adj)).symm
        rw [if_pos adj, if_pos word]
        rfl
      · have word : machinePacket g ≠ upperWord g i + 1 := by
          intro h; apply adj; rw [hi]; exact high.mp h.symm
        rw [if_neg adj, if_neg word]
        rfl
    · have href : ¬ r.hi < pn := by rw [hi]; exact above
      rw [if_neg above, if_neg href]
      by_cases inside : (lowerWord g i).toNat ≤ (machinePacket g).toNat
      · rw [if_pos inside, if_pos (show r.lo ≤ pn by rw [lo]; exact inside)]
        rfl
      · rw [if_neg inside, if_neg (show ¬ r.lo ≤ pn by rw [lo]; exact inside)]
        have isBelow : (machinePacket g).toNat < (lowerWord g i).toNat := Nat.lt_of_not_ge inside
        have near := predecessorWord (machinePacket g) (lowerWord g i) isBelow
        by_cases adj : pn + 1 = r.lo
        · have yes : machinePacket g = lowerWord g i - 1 := near.mpr (by rw [← lo]; exact adj)
          rw [if_pos adj, if_pos yes]
          change actionAt g i 116 = _
          cases rest with
          | nil =>
            have absent : ¬ i+1 < (machineCount g).toNat := by simp at length; omega
            simp [actionAt, absent, offsetUpdate]
          | cons n rest =>
            have existsNext : i+1 < (machineCount g).toNat := by simp at length; omega
            have next := (words 1 (by simp)).2
            change n.hi = (upperWord g (i+1)).toNat at next
            have nBound : n.hi < pnLimit := (canonical.1 n (by simp)).2
            have nextNear := successorWord (upperWord g (i+1)) (machinePacket g) (by rw [← next]; exact nBound)
            change actionAt g i 116 = offsetUpdate i (if n.hi + 1 = pn then .bridge 0 else .lower 0)
            by_cases bridge : n.hi + 1 = pn
            · rw [if_pos bridge]
              have word := nextNear.mpr (by rw [← next]; exact bridge)
              simp [actionAt, existsNext, offsetUpdate]
              exact word
            · rw [if_neg bridge]
              have word : upperWord g (i+1) + 1 ≠ machinePacket g := by
                intro h; apply bridge; rw [next]; exact nextNear.mp h
              simp [actionAt, existsNext, offsetUpdate]
              exact word
        · have word : machinePacket g ≠ lowerWord g i - 1 := by
            intro h; apply adj; rw [lo]; exact near.mp h
          rw [if_neg adj, if_neg word, if_pos rfl, offsetNext]
          apply ih (i+1) (by omega)
          · exact ⟨fun x hx => canonical.1 _ (List.mem_cons_of_mem r hx),
              (List.pairwise_cons.mp canonical.2).2⟩
          · intro j hj
            have found := words (j+1) (by simp; omega)
            have off : i+(j+1) = i+1+j := by omega
            rw [off] at found
            exact found

theorem agrees {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) :
    bodyAction g = Quic.RecvPN.select (machinePacket g).toNat (machineRanges g) := by
  have checked := selectFrom (g := g) (machineRanges g) 0
    (by rw [Nat.zero_add, rangesLength]) (canonicalRanges loaded legal)
    (fun j h => by simpa only [Nat.zero_add] using rangeWordsAt g h)
  rw [rangesLength] at checked
  unfold bodyAction
  rw [checked]
  cases Quic.RecvPN.select (machinePacket g).toNat (machineRanges g) <;> simp [offsetUpdate]

end Quic.RecvPN.X86_64
