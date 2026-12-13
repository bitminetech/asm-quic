import Proofs.QuicStreamReadRVSetup

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

structure Cursor (l : Load .linuxRV) (s : Guest) (m : RAMMachine)
    (bound remaining link dst skip count : Word) : Prop where
  info : Stable s m
  pc : At l.actualEntry m 90
  arena : m.regs.get? .x11 = some (key l s).arena
  boundReg : m.regs.get? .x13 = some bound
  extent : (key l s).values.arenaExtent = bound.toNat + 16
  remaining : m.regs.get? .x10 = some remaining
  link : m.regs.get? .x17 = some link
  dst : m.regs.get? .x14 = some dst
  skip : m.regs.get? .x15 = some skip
  count : m.regs.get? .x16 = some count

theorem maskCheck (link : Word) : link &&& 7#64 = 0#64 ↔ link.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  exact Iff.of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod link.toNat 3))

def headerTrace (l : Load .linuxRV) (s : Guest) (bound remaining link : Word) : List Access :=
  let k := key l s
  let len := read64 s (address k.arena (link.toNat + 8))
  [plain l.actualEntry 90 4] ++
      if link = 0 then [] else
      [plain l.actualEntry 94 4, plain l.actualEntry 98 4] ++
      if link &&& 7 ≠ 0 then [] else
      [plain l.actualEntry 102 4] ++
      if bound < link then [] else
      [plain l.actualEntry 106 4, plain l.actualEntry 110 4, readAt l.actualEntry 114 4 (address k.arena (link.toNat + 8)), plain l.actualEntry 118 2] ++
      if len = 0 then [] else
      [plain l.actualEntry 120 4] ++
      if bound - link < len then [] else
      [plain l.actualEntry 124 4] ++
      if remaining < len then [] else
      [plain l.actualEntry 128 2, readAt l.actualEntry 130 4 (address k.arena (link.toNat + 0))]

def headerExit (l : Load .linuxRV) (s : Guest) (bound remaining link : Word) : Nat :=
  let k := key l s
  let len := read64 s (address k.arena (link.toNat + 8))
  if link = 0 then 178 else
  if link &&& 7 ≠ 0 then 180 else
  if bound < link then 180 else
  if len = 0 then 180 else
  if bound - link < len then 180 else
  if remaining < len then 180 else
  134

theorem impossibleHeaderExit {actual target : Nat} {p : Prop}
    (exit : actual = target) (neq : target ≠ 134) (ok : actual = 134) : p :=
  (neq (exit.symm.trans ok)).elim

structure HeaderResult (l : Load .linuxRV) (s : Guest) (m t : RAMMachine)
    (bound remaining link dst skip count : Word) : Prop where
  info : Stable s t
  mem : t.mem = m.mem
  pc : At l.actualEntry t (headerExit l s bound remaining link)
  keep : ∀ r, r ≠ .nextPC → r ≠ .PC → r ≠ .x5 → r ≠ .x6 → r ≠ .x12 → r ≠ .x10 → r ≠ .x17 →
    t.regs.get? r = m.regs.get? r
  remainingNull : link = 0 → t.regs.get? .x10 = some remaining
  pointer : headerExit l s bound remaining link = 134 → t.regs.get? .x6 = some ((key l s).arena + link)
  len : headerExit l s bound remaining link = 134 →
    t.regs.get? .x12 = some (read64 s (address (key l s).arena (link.toNat + 8)))
  next : headerExit l s bound remaining link = 134 →
    t.regs.get? .x17 = some (read64 s (address (key l s).arena link.toNat))
  remaining : headerExit l s bound remaining link = 134 →
    t.regs.get? .x10 = some (remaining - read64 s (address (key l s).arena (link.toNat + 8)))

theorem headerWalk {l : Load .linuxRV} {s : Guest} {m90 : RAMMachine}
    {bound remaining link dst skip count : Word}
    (h : Loaded l s) (c : Cursor l s m90 bound remaining link dst skip count) :
    ∃ t, Executes l.actualEntry (headerTrace l s bound remaining link) m90 t ∧
      HeaderResult l s m90 t bound remaining link dst skip count := by
  let k := key l s
  let len := read64 s (address k.arena (link.toNat + 8))
  let next := read64 s (address k.arena (link.toNat + 0))
  have traceShape : headerTrace l s bound remaining link =
      [plain l.actualEntry 90 4] ++
      if link = 0 then [] else
      [plain l.actualEntry 94 4, plain l.actualEntry 98 4] ++
      if link &&& 7 ≠ 0 then [] else
      [plain l.actualEntry 102 4] ++
      if bound < link then [] else
      [plain l.actualEntry 106 4, plain l.actualEntry 110 4, readAt l.actualEntry 114 4 (address k.arena (link.toNat + 8)), plain l.actualEntry 118 2] ++
      if len = 0 then [] else
      [plain l.actualEntry 120 4] ++
      if bound - link < len then [] else
      [plain l.actualEntry 124 4] ++
      if remaining < len then [] else
      [plain l.actualEntry 128 2, readAt l.actualEntry 130 4 (address k.arena (link.toNat + 0))] := rfl
  have f90 := c.info
  have pc90 := c.pc
  have r90x17 : m90.regs.get? .x17 = some (link) := c.link
  have w90 := site90 h f90.framed pc90 r90x17
  have cond90 : branchCond (link) 0 .BEQ = decide (link = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchCond]
  simp only [cond90, decide_eq_true_eq] at w90
  by_cases bad90 : link = 0
  · simp only [if_pos bad90] at w90
    have exit : headerExit l s bound remaining link = 178 := by
      change (if link = 0 then 178 else if link &&& 7 ≠ 0 then 180 else if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134) = _
      simp only [if_pos bad90]
    refine ⟨jump l.actualEntry m90 178, ?_, f90.jump _ _, rfl, ?_, ?_, ?_, impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide)⟩
    · rw [traceShape]
      simpa only [if_pos bad90, List.append_nil, List.append_assoc] using (w90)
    · rw [exit]
      exact jumpPC _ _ _
    · intro r n pc x5 x6 x12 x10 x17
      exact (branchKeep pc n).trans (rfl)
    · intro _
      exact (branchKeep (by decide) (by decide)).trans c.remaining
  simp only [if_neg bad90] at w90
  let m94 := jump l.actualEntry m90 94
  have f94 : Stable s m94 := f90.jump _ _
  have pc94 : At l.actualEntry m94 94 := jumpPC _ _ _
  have pref94 := w90
  have r94x17 : m94.regs.get? .x17 = some (link) := (branchKeep (by decide) (by decide)).trans r90x17
  let m98 := advance l.actualEntry m94 94 4 .x5 (link &&& 7)
  have f98 : Stable s m98 := f94.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc98 : At l.actualEntry m98 98 := advancePC _ _ _ _ _ _
  have w94 : Executes l.actualEntry [plain l.actualEntry 94 4] m94 m98 := site94 h f94.framed pc94 r94x17
  have pref98 := append pref94 w94
  have r98x5 : m98.regs.get? .x5 = some (link &&& 7) := advanceRead _ (by decide)
  have w98 := site98 h f98.framed pc98 r98x5
  have cond98 : branchCond (link &&& 7) 0 .BNE = decide (link &&& 7 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchCond, bne_iff_ne]
  simp only [cond98, decide_eq_true_eq] at w98
  by_cases bad98 : link &&& 7 ≠ 0
  · simp only [if_pos bad98] at w98
    have exit : headerExit l s bound remaining link = 180 := by
      change (if link = 0 then 178 else if link &&& 7 ≠ 0 then 180 else if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134) = _
      simp only [if_neg bad90, if_pos bad98]
    refine ⟨jump l.actualEntry m98 180, ?_, f98.jump _ _, rfl, ?_, ?_, ?_, impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide)⟩
    · rw [traceShape]
      simpa only [if_neg bad90, if_pos bad98, List.append_nil, List.append_assoc] using (append pref98 w98)
    · rw [exit]
      exact jumpPC _ _ _
    · intro r n pc x5 x6 x12 x10 x17
      exact (branchKeep pc n).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans (rfl)))
    · intro zero
      exact (bad90 zero).elim
  simp only [if_neg bad98] at w98
  let m102 := jump l.actualEntry m98 102
  have f102 : Stable s m102 := f98.jump _ _
  have pc102 : At l.actualEntry m102 102 := jumpPC _ _ _
  have pref102 := append pref98 w98
  have r90x13 : m90.regs.get? .x13 = some (bound) := c.boundReg
  have r94x13 : m94.regs.get? .x13 = some (bound) := (branchKeep (by decide) (by decide)).trans r90x13
  have r98x13 : m98.regs.get? .x13 = some (bound) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r94x13
  have r102x13 : m102.regs.get? .x13 = some (bound) := (branchKeep (by decide) (by decide)).trans r98x13
  have r98x17 : m98.regs.get? .x17 = some (link) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r94x17
  have r102x17 : m102.regs.get? .x17 = some (link) := (branchKeep (by decide) (by decide)).trans r98x17
  have w102 := site102 h f102.framed pc102 r102x13 r102x17
  have cond102 : branchCond (bound) (link) .BLTU = decide (bound < link) := rfl
  simp only [cond102, decide_eq_true_eq] at w102
  by_cases bad102 : bound < link
  · simp only [if_pos bad102] at w102
    have exit : headerExit l s bound remaining link = 180 := by
      change (if link = 0 then 178 else if link &&& 7 ≠ 0 then 180 else if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134) = _
      simp only [if_neg bad90, if_neg bad98, if_pos bad102]
    refine ⟨jump l.actualEntry m102 180, ?_, f102.jump _ _, rfl, ?_, ?_, ?_, impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide)⟩
    · rw [traceShape]
      simpa only [if_neg bad90, if_neg bad98, if_pos bad102, List.append_nil, List.append_assoc] using (append pref102 w102)
    · rw [exit]
      exact jumpPC _ _ _
    · intro r n pc x5 x6 x12 x10 x17
      exact (branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans (rfl))))
    · intro zero
      exact (bad90 zero).elim
  simp only [if_neg bad102] at w102
  let m106 := jump l.actualEntry m102 106
  have f106 : Stable s m106 := f102.jump _ _
  have pc106 : At l.actualEntry m106 106 := jumpPC _ _ _
  have pref106 := append pref102 w102
  have r106x13 : m106.regs.get? .x13 = some (bound) := (branchKeep (by decide) (by decide)).trans r102x13
  have r106x17 : m106.regs.get? .x17 = some (link) := (branchKeep (by decide) (by decide)).trans r102x17
  let m110 := advance l.actualEntry m106 106 4 .x5 (bound - link)
  have f110 : Stable s m110 := f106.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc110 : At l.actualEntry m110 110 := advancePC _ _ _ _ _ _
  have w106 : Executes l.actualEntry [plain l.actualEntry 106 4] m106 m110 := site106 h f106.framed pc106 r106x13 r106x17
  have pref110 := append pref106 w106
  have r90x11 : m90.regs.get? .x11 = some (k.arena) := c.arena
  have r94x11 : m94.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r90x11
  have r98x11 : m98.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r94x11
  have r102x11 : m102.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r98x11
  have r106x11 : m106.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r102x11
  have r110x11 : m110.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r106x11
  have r110x17 : m110.regs.get? .x17 = some (link) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r106x17
  let m114 := advance l.actualEntry m110 110 4 .x6 (k.arena + link)
  have f114 : Stable s m114 := f110.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc114 : At l.actualEntry m114 114 := advancePC _ _ _ _ _ _
  have w110 : Executes l.actualEntry [plain l.actualEntry 110 4] m110 m114 := site110 h f110.framed pc110 r110x11 r110x17
  have pref114 := append pref110 w110
  have r114x6 : m114.regs.get? .x6 = some (k.arena + link) := advanceRead _ (by decide)
  let m118 := advance l.actualEntry m114 114 4 .x12 (len)
  have f118 : Stable s m118 := f114.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc118 : At l.actualEntry m118 118 := advancePC _ _ _ _ _ _
  have loan114 : arenaRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have align114 : k.arena.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have off114 : (link.toNat + 8) % 8 = 0 := by
    have q := (maskCheck link).mp (Classical.not_not.mp bad98)
    omega
  have fits114 : link.toNat + 8 + 8 ≤ (arenaRegion k).size := by
    have le := BitVec.not_lt.mp bad102
    change link.toNat ≤ bound.toNat at le
    change link.toNat + 8 + 8 ≤ k.values.arenaExtent
    rw [c.extent]
    omega
  have sc114 : ReadScope k (address k.arena (link.toNat + 8)) 8 :=
    scopeWord h.geometry loan114 align114 off114 fits114
  have loc114 : k.arena + link + 8 = address k.arena (link.toNat + 8) := by
    unfold address
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
    simp [BitVec.add_assoc]
  have w114 : Executes l.actualEntry [readAt l.actualEntry 114 4 (address k.arena (link.toNat + 8))] m114 m118 := by
    have w := site114 (loc := address k.arena (link.toNat + 8)) h f114.framed pc114 r114x6 loc114 sc114
      (sc114.1.resolve_right (by decide)).2
    rw [mappedWordStable h f114.framed sc114] at w
    exact w
  have pref118 := append pref114 w114
  have r118x12 : m118.regs.get? .x12 = some (len) := advanceRead _ (by decide)
  have w118 := site118 h f118.framed pc118 r118x12
  have cond118 : branchCond (len) 0 .BEQ = decide (len = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchCond]
  simp only [cond118, decide_eq_true_eq] at w118
  by_cases bad118 : len = 0
  · simp only [if_pos bad118] at w118
    have exit : headerExit l s bound remaining link = 180 := by
      change (if link = 0 then 178 else if link &&& 7 ≠ 0 then 180 else if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134) = _
      simp only [if_neg bad90, if_neg bad98, if_neg bad102, if_pos bad118]
    refine ⟨jump l.actualEntry m118 180, ?_, f118.jump _ _, rfl, ?_, ?_, ?_, impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide)⟩
    · rw [traceShape]
      simpa only [if_neg bad90, if_neg bad98, if_neg bad102, if_pos bad118, List.append_nil, List.append_assoc] using (append pref118 w118)
    · rw [exit]
      exact jumpPC _ _ _
    · intro r n pc x5 x6 x12 x10 x17
      exact (branchKeep pc n).trans ((advanceKeep _ pc n x12).trans ((advanceKeep _ pc n x6).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans (rfl))))))))
    · intro zero
      exact (bad90 zero).elim
  simp only [if_neg bad118] at w118
  let m120 := jump l.actualEntry m118 120
  have f120 : Stable s m120 := f118.jump _ _
  have pc120 : At l.actualEntry m120 120 := jumpPC _ _ _
  have pref120 := append pref118 w118
  have r110x5 : m110.regs.get? .x5 = some (bound - link) := advanceRead _ (by decide)
  have r114x5 : m114.regs.get? .x5 = some (bound - link) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r110x5
  have r118x5 : m118.regs.get? .x5 = some (bound - link) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r114x5
  have r120x5 : m120.regs.get? .x5 = some (bound - link) := (branchKeep (by decide) (by decide)).trans r118x5
  have r120x12 : m120.regs.get? .x12 = some (len) := (branchKeep (by decide) (by decide)).trans r118x12
  have w120 := site120 h f120.framed pc120 r120x5 r120x12
  have cond120 : branchCond (bound - link) (len) .BLTU = decide (bound - link < len) := rfl
  simp only [cond120, decide_eq_true_eq] at w120
  by_cases bad120 : bound - link < len
  · simp only [if_pos bad120] at w120
    have exit : headerExit l s bound remaining link = 180 := by
      change (if link = 0 then 178 else if link &&& 7 ≠ 0 then 180 else if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134) = _
      simp only [if_neg bad90, if_neg bad98, if_neg bad102, if_neg bad118, if_pos bad120]
    refine ⟨jump l.actualEntry m120 180, ?_, f120.jump _ _, rfl, ?_, ?_, ?_, impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide)⟩
    · rw [traceShape]
      simpa only [if_neg bad90, if_neg bad98, if_neg bad102, if_neg bad118, if_pos bad120, List.append_nil, List.append_assoc] using (append pref120 w120)
    · rw [exit]
      exact jumpPC _ _ _
    · intro r n pc x5 x6 x12 x10 x17
      exact (branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x12).trans ((advanceKeep _ pc n x6).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans (rfl)))))))))
    · intro zero
      exact (bad90 zero).elim
  simp only [if_neg bad120] at w120
  let m124 := jump l.actualEntry m120 124
  have f124 : Stable s m124 := f120.jump _ _
  have pc124 : At l.actualEntry m124 124 := jumpPC _ _ _
  have pref124 := append pref120 w120
  have r90x10 : m90.regs.get? .x10 = some (remaining) := c.remaining
  have r94x10 : m94.regs.get? .x10 = some (remaining) := (branchKeep (by decide) (by decide)).trans r90x10
  have r98x10 : m98.regs.get? .x10 = some (remaining) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r94x10
  have r102x10 : m102.regs.get? .x10 = some (remaining) := (branchKeep (by decide) (by decide)).trans r98x10
  have r106x10 : m106.regs.get? .x10 = some (remaining) := (branchKeep (by decide) (by decide)).trans r102x10
  have r110x10 : m110.regs.get? .x10 = some (remaining) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r106x10
  have r114x10 : m114.regs.get? .x10 = some (remaining) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r110x10
  have r118x10 : m118.regs.get? .x10 = some (remaining) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r114x10
  have r120x10 : m120.regs.get? .x10 = some (remaining) := (branchKeep (by decide) (by decide)).trans r118x10
  have r124x10 : m124.regs.get? .x10 = some (remaining) := (branchKeep (by decide) (by decide)).trans r120x10
  have r124x12 : m124.regs.get? .x12 = some (len) := (branchKeep (by decide) (by decide)).trans r120x12
  have w124 := site124 h f124.framed pc124 r124x10 r124x12
  have cond124 : branchCond (remaining) (len) .BLTU = decide (remaining < len) := rfl
  simp only [cond124, decide_eq_true_eq] at w124
  by_cases bad124 : remaining < len
  · simp only [if_pos bad124] at w124
    have exit : headerExit l s bound remaining link = 180 := by
      change (if link = 0 then 178 else if link &&& 7 ≠ 0 then 180 else if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134) = _
      simp only [if_neg bad90, if_neg bad98, if_neg bad102, if_neg bad118, if_neg bad120, if_pos bad124]
    refine ⟨jump l.actualEntry m124 180, ?_, f124.jump _ _, rfl, ?_, ?_, ?_, impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide), impossibleHeaderExit exit (by decide)⟩
    · rw [traceShape]
      simpa only [if_neg bad90, if_neg bad98, if_neg bad102, if_neg bad118, if_neg bad120, if_pos bad124, List.append_nil, List.append_assoc] using (append pref124 w124)
    · rw [exit]
      exact jumpPC _ _ _
    · intro r n pc x5 x6 x12 x10 x17
      exact (branchKeep pc n).trans ((branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x12).trans ((advanceKeep _ pc n x6).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans (rfl))))))))))
    · intro zero
      exact (bad90 zero).elim
  simp only [if_neg bad124] at w124
  let m128 := jump l.actualEntry m124 128
  have f128 : Stable s m128 := f124.jump _ _
  have pc128 : At l.actualEntry m128 128 := jumpPC _ _ _
  have pref128 := append pref124 w124
  have r128x10 : m128.regs.get? .x10 = some (remaining) := (branchKeep (by decide) (by decide)).trans r124x10
  have r128x12 : m128.regs.get? .x12 = some (len) := (branchKeep (by decide) (by decide)).trans r124x12
  let m130 := advance l.actualEntry m128 128 2 .x10 (remaining - len)
  have f130 : Stable s m130 := f128.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc130 : At l.actualEntry m130 130 := advancePC _ _ _ _ _ _
  have w128 : Executes l.actualEntry [plain l.actualEntry 128 2] m128 m130 := site128 h f128.framed pc128 r128x10 r128x12
  have pref130 := append pref128 w128
  have r118x6 : m118.regs.get? .x6 = some (k.arena + link) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r114x6
  have r120x6 : m120.regs.get? .x6 = some (k.arena + link) := (branchKeep (by decide) (by decide)).trans r118x6
  have r124x6 : m124.regs.get? .x6 = some (k.arena + link) := (branchKeep (by decide) (by decide)).trans r120x6
  have r128x6 : m128.regs.get? .x6 = some (k.arena + link) := (branchKeep (by decide) (by decide)).trans r124x6
  have r130x6 : m130.regs.get? .x6 = some (k.arena + link) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r128x6
  let m134 := advance l.actualEntry m130 130 4 .x17 (next)
  have f134 : Stable s m134 := f130.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc134 : At l.actualEntry m134 134 := advancePC _ _ _ _ _ _
  have loan130 : arenaRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have align130 : k.arena.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have off130 : (link.toNat + 0) % 8 = 0 := by
    have q := (maskCheck link).mp (Classical.not_not.mp bad98)
    omega
  have fits130 : link.toNat + 0 + 8 ≤ (arenaRegion k).size := by
    have le := BitVec.not_lt.mp bad102
    change link.toNat ≤ bound.toNat at le
    change link.toNat + 0 + 8 ≤ k.values.arenaExtent
    rw [c.extent]
    omega
  have sc130 : ReadScope k (address k.arena (link.toNat + 0)) 8 :=
    scopeWord h.geometry loan130 align130 off130 fits130
  have loc130 : k.arena + link + 0 = address k.arena (link.toNat + 0) := by
    unfold address
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
    simp
  have w130 : Executes l.actualEntry [readAt l.actualEntry 130 4 (address k.arena (link.toNat + 0))] m130 m134 := by
    have w := site130 (loc := address k.arena (link.toNat + 0)) h f130.framed pc130 r130x6 loc130 sc130
      (sc130.1.resolve_right (by decide)).2
    rw [mappedWordStable h f130.framed sc130] at w
    exact w
  have pref134 := append pref130 w130
  have r134x6 : m134.regs.get? .x6 = some (k.arena + link) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r130x6
  have r130x12 : m130.regs.get? .x12 = some (len) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r128x12
  have r134x12 : m134.regs.get? .x12 = some (len) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r130x12
  have r134x17 : m134.regs.get? .x17 = some (next) := advanceRead _ (by decide)
  have r130x10 : m130.regs.get? .x10 = some (remaining - len) := advanceRead _ (by decide)
  have r134x10 : m134.regs.get? .x10 = some (remaining - len) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r130x10
  refine ⟨m134, ?_, f134, rfl, ?_, ?_, fun zero => (bad90 zero).elim, fun _ => r134x6, fun _ => r134x12, fun _ => r134x17, fun _ => r134x10⟩
  · rw [traceShape]
    simpa only [if_neg bad90, if_neg bad98, if_neg bad102, if_neg bad118, if_neg bad120, if_neg bad124, List.append_assoc] using pref134
  · change At l.actualEntry m134 (if link = 0 then 178 else if link &&& 7 ≠ 0 then 180 else if bound < link then 180 else if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134)
    simp only [if_neg bad90, if_neg bad98, if_neg bad102, if_neg bad118, if_neg bad120, if_neg bad124]
    exact pc134
  · intro r n pc x5 x6 x12 x10 x17
    exact (advanceKeep _ pc n x17).trans ((advanceKeep _ pc n x10).trans ((branchKeep pc n).trans ((branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x12).trans ((advanceKeep _ pc n x6).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans ((branchKeep pc n).trans ((advanceKeep _ pc n x5).trans ((branchKeep pc n).trans (rfl))))))))))))

end Quic.StreamRead.RISCV64
