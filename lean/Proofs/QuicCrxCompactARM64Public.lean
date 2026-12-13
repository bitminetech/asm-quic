import Proofs.QuicCrxCompactARM64Bounds

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure PublicInput (a b : State) : Prop where
  space : reg a.cpu 0#5 = reg b.cpu 0#5
  origin : inputBase a = inputBase b
  taken : inputTaken a = inputTaken b
  count : inputCount a = inputCount b
  ranges : ∀ i, i < 4 → i < inputCount a → inputRanges a i = inputRanges b i

theorem publicInput {os : OS} {l l' : Load os.profile} {s s' : State}
    (agree : agreement (machine os) l l' s s') :
    PublicInput s s' := by
  have space : reg s.cpu 0#5 = reg s'.cpu 0#5 := congrArg Public.space agree.1
  have view : PublicMetadata s.cpu.mem.read8 s'.cpu.mem.read8 (reg s.cpu 0#5) := agree.2
  unfold PublicMetadata at view
  simp only [read64Layout] at view
  refine ⟨space, ?_, ?_, ?_, ?_⟩
  · unfold inputBase
    rw [← space]
    exact view.1
  · unfold inputTaken
    rw [← space]
    exact view.2.1
  · unfold inputCount
    rw [← space, view.2.2.1]
  · intro j bound active
    have r := view.2.2.2 j bound active
    unfold rangeAt at r
    simp only [read64Layout] at r
    have starts := congrArg Range.start r
    have ends := congrArg Range.stop r
    unfold inputRanges rangeWords
    rw [← space]
    refine Prod.ext (BitVec.eq_of_toNat_eq starts) (BitVec.eq_of_toNat_eq ?_)
    simpa only [slotAt, offsetAdd] using ends

theorem rangeSeriesAgree {a b : Nat → Word × Word} {i n : Nat}
    (h : ∀ j, i ≤ j → j < i+n → a j = b j) :
    rangeSeries a i n = rangeSeries b i n := by
  rw [rangeSeriesMap, rangeSeriesMap]
  apply List.map_congr_left
  intro j hj
  rw [h (i+j) (by omega) (by have t := List.mem_range.mp hj; omega)]

theorem publicDecode {a b : State} (rel : PublicInput a b) (ca : inputCount a ≤ 4) :
    (inputState a).base = (inputState b).base ∧ (inputState a).taken = (inputState b).taken ∧
      (inputState a).ranges = (inputState b).ranges := by
  have cb : inputCount b ≤ 4 := rel.count ▸ ca
  have av := decodedHeader a.cpu.mem (reg a.cpu 0#5) (reg a.cpu 1#5) ca
  have bv := decodedHeader b.cpu.mem (reg b.cpu 0#5) (reg b.cpu 1#5) cb
  change (inputState a).base = (inputBase a).toNat ∧ (inputState a).taken = (inputTaken a).toNat ∧
    (inputState a).ranges = rangeSeries (inputRanges a) 0 (inputCount a) at av
  change (inputState b).base = (inputBase b).toNat ∧ (inputState b).taken = (inputTaken b).toNat ∧
    (inputState b).ranges = rangeSeries (inputRanges b) 0 (inputCount b) at bv
  refine ⟨av.1.trans ((congrArg BitVec.toNat rel.origin).trans bv.1.symm),
    av.2.1.trans ((congrArg BitVec.toNat rel.taken).trans bv.2.1.symm), ?_⟩
  rw [av.2.2, bv.2.2, ← rel.count]
  exact rangeSeriesAgree fun j _ hj => rel.ranges j (by omega) (by omega)

theorem publicStatus {a b : Quic.Reference.CrxCompact.State}
    (h : a.base = b.base ∧ a.taken = b.taken ∧ a.ranges = b.ranges) : status a = status b := by
  unfold status valid contiguousPrefix
  rw [h.1, h.2.1, h.2.2]

theorem scanLoopPublic {base : Word} {slot : Nat → Word} {a b : Nat → Word × Word}
    (i n : Nat) (e : Word) (h : ∀ j, i < j → j ≤ i+n → a j = b j) :
    scanLoopTrace base slot a i e n = scanLoopTrace base slot b i e n ∧
      scanLoopEnd a i e n = scanLoopEnd b i e n := by
  induction n generalizing i e with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have r := h (i+1) (by omega) (by omega)
    have tail := ih (i+1) (b (i+1)).2 (fun j lo hi => h j (by omega) (by omega))
    simp only [scanLoopTrace, scanLoopEnd, r, tail.1, tail.2, and_self]

theorem guardPublic {base space taken : Word} {a b : Nat → Word × Word}
    (n : Nat) (h : ∀ j, j < n → a j = b j) :
    rangesGuardTrace base space taken a n = rangesGuardTrace base space taken b n ∧
      rangesGuardEnd taken a n = rangesGuardEnd taken b n := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    have r := h 0 (by omega)
    have tail := scanLoopPublic (base := base) (slot := slotAt space) (a := a) (b := b) 0 n
      (b 0).2 (fun j _ hi => h j (by omega))
    simp only [rangesGuardTrace, rangesGuardEnd, r, tail.1, tail.2, and_self]

theorem checkedTracePublic {os : OS} {l l' : Load os.profile} {s s' : State}
    (agree : agreement (machine os) l l' s s') (count : inputCount s ≤ 4) :
    checkedTrace (key l s) s = checkedTrace (key l' s') s' := by
  have keyEq : key l s = key l' s' := agree.1
  have pub := publicInput agree
  have model := publicDecode pub count
  have statusEq := publicStatus model
  have pcEq : validationPC s = validationPC s' := by
    unfold validationPC
    rw [statusEq, model.2.1]
  have pathEq : returnPath s = returnPath s' := by unfold returnPath; rw [statusEq]
  unfold checkedTrace
  simp only [← keyEq, pcEq, pathEq]
  have g := guardPublic (base := (key l s).entry) (space := reg s'.cpu 0#5)
    (taken := inputTaken s') (n := inputCount s') (a := inputRanges s) (b := inputRanges s')
    (fun j hj => pub.ranges j (by have h := pub.count; omega) (by rw [pub.count]; exact hj))
  have initial : validationTrace (key l s).entry s = validationTrace (key l s).entry s' := by
    unfold validationTrace
    dsimp only
    rw [pub.space, pub.taken, pub.count, pub.origin, g.1, g.2]
  rw [initial, pub.taken, pub.count, model.2.2]
  split
  · rename_i yes
    have positive := (copyPC s' yes).2
    have bound : 0 < inputCount s := by
      have view := decodedHeader s.cpu.mem (reg s.cpu 0#5) (reg s.cpu 1#5) count
      apply Classical.byContradiction
      intro z
      have eq : inputCount s = 0 := by omega
      have no : (inputState s).ranges = [] := by
        have ranges : (inputState s).ranges = rangeSeries (inputRanges s) 0 (inputCount s) := view.2.2
        rw [ranges, eq]
        rfl
      have facts := nonzeroStateValid (copyPC s' yes).1 positive
      obtain ⟨a, t, h, _⟩ := facts
      rw [model.2.2] at no
      rw [no] at h
      contradiction
    rw [pub.ranges 0 (by decide) bound]
  · rfl

end Quic.CrxCompact.ARM64
