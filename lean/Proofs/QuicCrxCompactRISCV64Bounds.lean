import Proofs.QuicCrxCompactRISCV64Start

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- A public sequence of register-only instructions up to an exit or the first mutation. -/
abbrev Route := List Nat × Nat

def branchRoute (taken : Word) : Route :=
  ([124], if taken = 0 then 308 else 128)

def roomRoute (last taken : Word) : Route :=
  if 4080 < last.toNat then ([112,116,120],292)
  else ([112,116,120] ++ (branchRoute taken).1, (branchRoute taken).2)

def absoluteRoute (base last taken : Word) : Route :=
  let total := base + last
  if total.toNat < base.toNat then ([96,100],300)
  else if total >>> 62 ≠ 0 then ([96,100,104,108],300)
  else ([96,100,104,108] ++ (roomRoute last taken).1, (roomRoute last taken).2)

def boundsRoute (base last taken : Word) : Route :=
  if last.toNat < taken.toNat then ([92],300)
  else (92 :: (absoluteRoute base last taken).1, (absoluteRoute base last taken).2)

structure AtEnd (c : Cursor l s i) (last : Word) : Prop extends Initial c where
  high : G.a5.get c.cpu = last

theorem AtEnd.jump {c : Cursor l s i} (h : AtEnd c last) (j : Nat) : AtEnd (c.jump j) last :=
  ⟨h.toInitial.jump j, (c.jumpReg j .a5).trans h.high⟩

theorem AtEnd.temp {c : Cursor l s i} (h : AtEnd c last) (v : Word) :
    AtEnd (c.write .t0 v) last := by
  refine ⟨⟨h.unchanged, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals
    simp (config := {decide := true}) only [Cursor.getWriteOther, h.space, h.block, h.count,
      h.base, h.taken, h.high]

def Follows (c : Cursor l s i) (last : Word) (path : Route) : Prop :=
  ∃ t : Cursor l s path.2, Executes l s (path.1.map (plain l.actualEntry)) c.cpu t.cpu ∧ AtEnd t last

theorem checkRoom (entry : Entered machine l s) (c : Cursor l s 112) (h : AtEnd c last) :
    Follows c last (roomRoute last (takenWord l s)) := by
  let d := c.write .t0 4096
  let e := d.write .t0 4080
  have hd : AtEnd d last := h.temp _
  have he : AtEnd e last := hd.temp _
  have a := c.lui entry (by decide +kernel) .t0 rfl
  have b : Executes l s [plain l.actualEntry 116] d.cpu e.cpu := by
    have x := d.addi entry (by decide +kernel) (some .t0) .t0 (-16) rfl
    change Executes l s [plain l.actualEntry 116] d.cpu
      (d.write .t0 (G.t0.get d.cpu + sign_extend (m := 64) (-16#12))).cpu at x
    rw [show G.t0.get d.cpu = 4096 from c.getWriteSelf _ _] at x
    exact x
  have test := e.branch entry (by decide +kernel) 292 (by decide) (some .t0) (some .a5)
    172 .BLTU (.inr (.inl rfl)) (by change l.actualEntry + 120#64 + 172#64 = l.actualEntry + 292#64; bv_omega) rfl
  change Executes l s [plain l.actualEntry 120] e.cpu
    (e.jump (if branchCond (G.t0.get e.cpu) (G.a5.get e.cpu) .BLTU then 292 else 124)).cpu at test
  have target : (if branchCond (G.t0.get e.cpu) (G.a5.get e.cpu) .BLTU then 292 else 124) =
      (if 4080 < last.toNat then 292 else 124) := by
    rw [he.high, show G.t0.get e.cpu = 4080 from d.getWriteSelf _ _]
    simp [branchCond]
  rw [target] at test
  unfold roomRoute
  split
  next bad =>
    rw [if_pos bad] at test
    exact ⟨_, chainAppend a (chainAppend b test), he.jump 292⟩
  next good =>
    rw [if_neg good] at test
    let f := e.jump 124
    have hf : AtEnd f last := he.jump _
    have finish := f.branch entry (by decide +kernel) 308 (by decide) (some .a4) none 184
      .BEQ (.inr (.inr (.inl rfl))) (by change l.actualEntry + 124#64 + 184#64 = l.actualEntry + 308#64; bv_omega) rfl
    change Executes l s [plain l.actualEntry 124] f.cpu
      (f.jump (if (G.a4.get f.cpu == 0) = true then 308 else 128)).cpu at finish
    have dest : (if (G.a4.get f.cpu == 0) = true then 308 else 128) =
        (if takenWord l s = 0 then 308 else 128) := by simp [hf.taken]
    rw [dest] at finish
    exact ⟨_, chainAppend a (chainAppend b (chainAppend test finish)), hf.jump _⟩

theorem checkAbsolute (entry : Entered machine l s) (c : Cursor l s 96) (h : AtEnd c last) :
    Follows c last (absoluteRoute (baseWord l s) last (takenWord l s)) := by
  let total := baseWord l s + last
  let d := c.write .t0 total
  let e := d.jump 104
  let f := e.write .t0 (total >>> 62)
  have hd : AtEnd d last := h.temp _
  have he : AtEnd e last := hd.jump _
  have hf : AtEnd f last := he.temp _
  have a : Executes l s [plain l.actualEntry 96] c.cpu d.cpu := by
    have x := c.bin entry (by decide +kernel) .a3 .a5 .t0 false rfl
    simp only [Bool.false_eq_true, if_false, h.base, h.high] at x
    exact x
  have addCheck := d.branch entry (by decide +kernel) 300 (by decide) (some .t0) (some .a3)
    200 .BLTU (.inr (.inl rfl)) (by change l.actualEntry + 100#64 + 200#64 = l.actualEntry + 300#64; bv_omega) rfl
  change Executes l s [plain l.actualEntry 100] d.cpu
    (d.jump (if branchCond (G.t0.get d.cpu) (G.a3.get d.cpu) .BLTU then 300 else 104)).cpu at addCheck
  have sum : G.t0.get d.cpu = total := c.getWriteSelf _ _
  have target : (if branchCond (G.t0.get d.cpu) (G.a3.get d.cpu) .BLTU then 300 else 104) =
      (if total.toNat < (baseWord l s).toNat then 300 else 104) := by
    simp [branchCond, sum, hd.base]
  rw [target] at addCheck
  by_cases wrap : total.toNat < (baseWord l s).toNat
  · rw [if_pos wrap] at addCheck
    simp only [absoluteRoute, show (baseWord l s + last).toNat < (baseWord l s).toNat from wrap, if_true]
    exact ⟨_, chainAppend a addCheck, hd.jump 300⟩
  rw [if_neg wrap] at addCheck
  have shift : Executes l s [plain l.actualEntry 104] e.cpu f.cpu := by
    have x := e.srli entry (by decide +kernel) .t0 .t0 rfl
    rw [show G.t0.get e.cpu = total from (d.jumpReg _ _).trans sum] at x
    exact x
  have highCheck := f.branch entry (by decide +kernel) 300 (by decide) (some .t0) none
    192 .BNE (.inr (.inr (.inr rfl))) (by change l.actualEntry + 108#64 + 192#64 = l.actualEntry + 300#64; bv_omega) rfl
  change Executes l s [plain l.actualEntry 108] f.cpu
    (f.jump (if branchCond (G.t0.get f.cpu) 0 .BNE then 300 else 112)).cpu at highCheck
  have highTarget : (if branchCond (G.t0.get f.cpu) 0 .BNE then 300 else 112) =
      (if total >>> 62 ≠ 0 then 300 else 112) := by
    simp [branchCond, show G.t0.get f.cpu = total >>> 62 from e.getWriteSelf _ _]
  rw [highTarget] at highCheck
  simp only [absoluteRoute, show ¬(baseWord l s + last).toNat < (baseWord l s).toNat from wrap, if_false]
  split
  next bad =>
    rw [if_pos bad] at highCheck
    exact ⟨_, chainAppend a (chainAppend addCheck (chainAppend shift highCheck)), hf.jump 300⟩
  next good =>
    rw [if_neg good] at highCheck
    obtain ⟨t, rest, final⟩ := checkRoom entry _ (hf.jump 112)
    exact ⟨t, chainAppend a (chainAppend addCheck (chainAppend shift (chainAppend highCheck rest))), final⟩

theorem checkBounds (entry : Entered machine l s) (c : Cursor l s 92) (h : AtEnd c last) :
    Follows c last (boundsRoute (baseWord l s) last (takenWord l s)) := by
  have test := c.branch entry (by decide +kernel) 300 (by decide) (some .a5) (some .a4)
    208 .BLTU (.inr (.inl rfl)) (by change l.actualEntry + 92#64 + 208#64 = l.actualEntry + 300#64; bv_omega) rfl
  change Executes l s [plain l.actualEntry 92] c.cpu
    (c.jump (if branchCond (G.a5.get c.cpu) (G.a4.get c.cpu) .BLTU then 300 else 96)).cpu at test
  have dest : (if branchCond (G.a5.get c.cpu) (G.a4.get c.cpu) .BLTU then 300 else 96) =
      (if last.toNat < (takenWord l s).toNat then 300 else 96) := by simp [branchCond,h.high,h.taken]
  rw [dest] at test
  unfold boundsRoute
  split
  next bad =>
    rw [if_pos bad] at test
    exact ⟨_, test, h.jump 300⟩
  next good =>
    rw [if_neg good] at test
    obtain ⟨t, rest, final⟩ := checkAbsolute entry _ (h.jump 96)
    exact ⟨t, chainAppend test rest, final⟩

end Quic.CrxCompact.RISCV64
