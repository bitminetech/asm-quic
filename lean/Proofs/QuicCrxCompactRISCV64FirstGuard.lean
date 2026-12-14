import Proofs.QuicCrxCompactRISCV64First

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def firstRoute (lo hi taken : Word) : Route :=
  if hi.toNat ≤ lo.toNat then ([40],300)
  else if taken = 0 then ([40,44],56)
  else if lo ≠ 0 then ([40,44,48],300)
  else ([40,44,48,52],if hi.toNat < taken.toNat then 300 else 56)

theorem firstRouteOK (lo hi taken : Word) :
    (firstRoute lo hi taken).2 = 56 ↔
      lo.toNat < hi.toNat ∧ (taken = 0 ∨ lo = 0 ∧ taken.toNat ≤ hi.toNat) := by
  unfold firstRoute
  split
  next bad => simp [Nat.not_lt.mpr bad]
  next good =>
    rw [and_iff_right (Nat.lt_of_not_ge good)]
    split
    next empty => simp [empty]
    next someTaken =>
      simp only [someTaken, false_or]
      split
      next nonzero => simp only [nonzero, false_and]; decide
      next zero =>
        have z : lo = 0 := Classical.byContradiction zero
        rw [and_iff_right z]
        split <;> simp_all

theorem firstSites (lo hi taken : Word) :
    (firstRoute lo hi taken).1.length ≤ 4 ∧
    (∀ i ∈ (firstRoute lo hi taken).1, i ∈ offsets) ∧
    ((firstRoute lo hi taken).2 = 56 ∨ (firstRoute lo hi taken).2 = 300) := by
  suffices (firstRoute lo hi taken).1.length ≤ 4 ∧
      (firstRoute lo hi taken).1.all (fun i => decide (i ∈ offsets)) = true ∧
      ((firstRoute lo hi taken).2 = 56 ∨ (firstRoute lo hi taken).2 = 300) by
    exact ⟨this.1, fun i hi => of_decide_eq_true (List.all_eq_true.mp this.2.1 i hi), this.2.2⟩
  unfold firstRoute
  repeat' first | split | decide +kernel

def firstChecks (l : Load .linuxRV) (s : Guest) : Route :=
  firstRoute (lowWord l s 0) (highWord l s 0) (takenWord l s)

def HeadFollows (c : Cursor l s 40) (path : Route) : Prop :=
  ∃ t : Cursor l s path.2, Executes l s (path.1.map (plain l.actualEntry)) c.cpu t.cpu ∧ Head t

theorem checkFirst (entry : Entered machine l s) (c : Cursor l s 40) (h : Head c) :
    HeadFollows c (firstChecks l s) := by
  let lo := lowWord l s 0
  let hi := highWord l s 0
  let taken := takenWord l s
  have a := c.branchAt entry (by decide +kernel) 300 (by decide) (some .t0) (some .a5) 260 .BGEU
    (.inl rfl) (by change l.actualEntry + 40#64 + 260#64 = l.actualEntry + 300#64; bv_omega) rfl
    (if hi.toNat ≤ lo.toNat then 300 else 44) (by simp [srcValue,branchCond,h.low,h.high,hi,lo])
  unfold firstChecks firstRoute
  split
  next bad =>
    rw [if_pos bad] at a
    exact ⟨c.jump 300,a,h.jump 300⟩
  next good =>
    rw [if_neg good] at a
    let d := c.jump 44
    have hd : Head d := h.jump _
    have b := d.branchAt entry (by decide +kernel) 56 (by decide) (some .a4) none 12 .BEQ
      (.inr (.inr (.inl rfl))) (by change l.actualEntry + 44#64 + 12#64 = l.actualEntry + 56#64; bv_omega) rfl
      (if taken = 0 then 56 else 48) (by simp [srcValue,branchCond,hd.taken,taken])
    split
    next zero =>
      rw [if_pos zero] at b
      exact ⟨d.jump 56,chainAppend a b,hd.jump 56⟩
    next consumed =>
      rw [if_neg consumed] at b
      let e := d.jump 48
      have he : Head e := hd.jump _
      have guard := e.branchAt entry (by decide +kernel) 300 (by decide) (some .t0) none 252 .BNE
        (.inr (.inr (.inr rfl))) (by change l.actualEntry + 48#64 + 252#64 = l.actualEntry + 300#64; bv_omega) rfl
        (if lo ≠ 0 then 300 else 52) (by simp [srcValue,branchCond,he.low,lo])
      split
      next nonzero =>
        rw [if_pos nonzero] at guard
        exact ⟨e.jump 300,chainAppend a (chainAppend b guard),he.jump 300⟩
      next zero =>
        rw [if_neg zero] at guard
        let f := e.jump 52
        have hf : Head f := he.jump _
        have fits := f.branchAt entry (by decide +kernel) 300 (by decide) (some .a5) (some .a4) 248 .BLTU
          (.inr (.inl rfl)) (by change l.actualEntry + 52#64 + 248#64 = l.actualEntry + 300#64; bv_omega) rfl
          (if hi.toNat < taken.toNat then 300 else 56) (by simp [srcValue,branchCond,hf.high,hf.taken,hi,taken])
        exact ⟨f.jump (if hi.toNat < taken.toNat then 300 else 56),chainAppend a (chainAppend b (chainAppend guard fits)),hf.jump _⟩

end Quic.CrxCompact.RISCV64
