import Proofs.QuicStreamReadRVCapacity

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def setupValid (l : Load .linuxRV) (s : Guest) : Prop :=
  let k := key l s
  let count := capacityCount l s
  let off := read64 s (address k.request 0)
  let arena := read64 s (address k.extents 0)
  let high := read64 s (address k.stream 96)
  let low := read64 s (address k.stream 88)
  let avail := high - off
  let skip := off - low
  let remaining := avail + skip
  ¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16)

instance (l : Load .linuxRV) (s : Guest) : Decidable (setupValid l s) := by
  unfold setupValid
  infer_instance

def setupTrace (l : Load .linuxRV) (s : Guest) : List Access :=
  let k := key l s
  let count := capacityCount l s
  let off := read64 s (address k.request 0)
  let arena := read64 s (address k.extents 0)
  let high := read64 s (address k.stream 96)
  let low := read64 s (address k.stream 88)
  let avail := high - off
  let skip := off - low
  let remaining := avail + skip
  [plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
  if high >>> 62 ≠ 0 then [] else
  [plain l.actualEntry 44 4] ++
  if high < off then [] else
  [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
  if avail < count then [] else
  [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
  if off < low then [] else
  [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
  if arena < remaining then [] else
  [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
  if arena < 16 then [] else
  [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]

structure SetupResult (l : Load .linuxRV) (s : Guest) (m : RAMMachine) : Prop where
  info : Stable s m
  mem : m.mem = s.machine.mem
  pc : At l.actualEntry m (if setupValid l s then 90 else 180)
  remaining : setupValid l s → m.regs.get? .x10 =
    some ((read64 s (address (key l s).stream 96) - read64 s (address (key l s).request 0)) +
      (read64 s (address (key l s).request 0) - read64 s (address (key l s).stream 88)))
  arena : setupValid l s → m.regs.get? .x11 = some (key l s).arena
  bound : setupValid l s → m.regs.get? .x13 = some (read64 s (address (key l s).extents 0) - 16)
  dst : setupValid l s → m.regs.get? .x14 = some ((key l s).dst + capacityStart l s)
  skip : setupValid l s → m.regs.get? .x15 =
    some (read64 s (address (key l s).request 0) - read64 s (address (key l s).stream 88))
  count : setupValid l s → m.regs.get? .x16 = some (capacityCount l s)
  head : setupValid l s → m.regs.get? .x17 = some (read64 s (address (key l s).stream 72))

theorem setupWalk {l : Load .linuxRV} {s : Guest} {m26 : RAMMachine} (h : Loaded l s)
    (cap : CapacityResult l s m26) (fit : destinationFits (key l s).values)
    (positive : (key l s).values.count ≠ 0) :
    ∃ t, Executes l.actualEntry (setupTrace l s) m26 t ∧ SetupResult l s t := by
  let k := key l s
  let start := capacityStart l s
  let count := capacityCount l s
  let off := read64 s (address k.request 0)
  let arena := read64 s (address k.extents 0)
  let high := read64 s (address k.stream 96)
  let low := read64 s (address k.stream 88)
  let head := read64 s (address k.stream 72)
  let avail := high - off
  let skip := off - low
  let remaining := avail + skip
  have f26 := cap.info
  have pc26 : At l.actualEntry m26 26 := by
    simpa only [if_neg (not_not_intro fit), if_neg positive] using cap.pc
  have r26x15 : m26.regs.get? .x15 = some start := cap.start fit
  have r26x16 : m26.regs.get? .x16 = some count := cap.count fit
  have r26x14 : m26.regs.get? .x14 = some (k.dst) := (cap.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (reg_known (h.registers _ (by simp)))
  let m28 := advance l.actualEntry m26 26 2 .x14 (k.dst + start)
  have f28 : Stable s m28 := f26.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc28 : At l.actualEntry m28 28 := advancePC _ _ _ _ _ _
  have w26 : Executes l.actualEntry [plain l.actualEntry 26 2] m26 m28 := site26 h f26.framed pc26 r26x14 r26x15
  have pref28 := w26
  have r26x12 : m26.regs.get? .x12 = some (k.request) := (cap.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (reg_known (h.registers _ (by simp)))
  have r28x12 : m28.regs.get? .x12 = some (k.request) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r26x12
  let m30 := advance l.actualEntry m28 28 2 .x15 (off)
  have f30 : Stable s m30 := f28.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc30 : At l.actualEntry m30 30 := advancePC _ _ _ _ _ _
  have loan28 : requestRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have align28 : k.request.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have sc28 : ReadScope k (address k.request 0) 8 :=
    scopeWord h.geometry loan28 align28 (by decide) (by change 0+8 ≤ 16; decide)
  have w28 : Executes l.actualEntry [readAt l.actualEntry 28 2 (address k.request 0)] m28 m30 := by
    have w := site28 (loc := address k.request 0) h f28.framed pc28 r28x12 rfl sc28
      (sc28.1.resolve_right (by decide)).2
    rw [mappedWordStable h f28.framed sc28] at w
    exact w
  have pref30 := append pref28 w28
  have r26x13 : m26.regs.get? .x13 = some (k.extents) := (cap.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (reg_known (h.registers _ (by simp)))
  have r28x13 : m28.regs.get? .x13 = some (k.extents) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r26x13
  have r30x13 : m30.regs.get? .x13 = some (k.extents) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r28x13
  let m32 := advance l.actualEntry m30 30 2 .x13 (arena)
  have f32 : Stable s m32 := f30.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc32 : At l.actualEntry m32 32 := advancePC _ _ _ _ _ _
  have loan30 : extentsRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have align30 : k.extents.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have sc30 : ReadScope k (address k.extents 0) 8 :=
    scopeWord h.geometry loan30 align30 (by decide) (by change 0+8 ≤ 24; decide)
  have w30 : Executes l.actualEntry [readAt l.actualEntry 30 2 (address k.extents 0)] m30 m32 := by
    have w := site30 (loc := address k.extents 0) h f30.framed pc30 r30x13 rfl sc30
      (sc30.1.resolve_right (by decide)).2
    rw [mappedWordStable h f30.framed sc30] at w
    exact w
  have pref32 := append pref30 w30
  have r26x10 : m26.regs.get? .x10 = some (k.stream) := (cap.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (reg_known (h.registers _ (by simp)))
  have r28x10 : m28.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r26x10
  have r30x10 : m30.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r28x10
  have r32x10 : m32.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r30x10
  let m36 := advance l.actualEntry m32 32 4 .x5 (high)
  have f36 : Stable s m36 := f32.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc36 : At l.actualEntry m36 36 := advancePC _ _ _ _ _ _
  have loan32 : streamRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have align32 : k.stream.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have sc32 : ReadScope k (address k.stream 96) 8 :=
    scopeWord h.geometry loan32 align32 (by decide) (by change 96+8 ≤ 352; decide)
  have w32 : Executes l.actualEntry [readAt l.actualEntry 32 4 (address k.stream 96)] m32 m36 := by
    have w := site32 (loc := address k.stream 96) h f32.framed pc32 r32x10 rfl sc32
      (sc32.1.resolve_right (by decide)).2
    rw [mappedWordStable h f32.framed sc32] at w
    exact w
  have pref36 := append pref32 w32
  have r36x5 : m36.regs.get? .x5 = some (high) := advanceRead _ (by decide)
  let m40 := advance l.actualEntry m36 36 4 .x6 (high >>> 62)
  have f40 : Stable s m40 := f36.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc40 : At l.actualEntry m40 40 := advancePC _ _ _ _ _ _
  have w36 : Executes l.actualEntry [plain l.actualEntry 36 4] m36 m40 := site36 h f36.framed pc36 r36x5
  have pref40 := append pref36 w36
  have r40x6 : m40.regs.get? .x6 = some (high >>> 62) := advanceRead _ (by decide)
  have w40 := site40 h f40.framed pc40 r40x6
  have cond40 : branchCond (high >>> 62) 0 .BNE = decide (high >>> 62 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchCond, bne_iff_ne]
  simp only [cond40, decide_eq_true_eq] at w40
  by_cases bad40 : high >>> 62 ≠ 0
  · simp only [if_pos bad40] at w40
    have fail : ¬ setupValid l s := by
      change ¬ (¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16))
      intro valid
      exact valid.1 bad40
    refine ⟨jump l.actualEntry m40 180, ?_, f40.jump _ _, cap.mem, ?_, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim⟩
    · change Executes l.actualEntry ([plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
      if high >>> 62 ≠ 0 then [] else
      [plain l.actualEntry 44 4] ++
      if high < off then [] else
      [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
      if avail < count then [] else
      [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
      if off < low then [] else
      [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
      if arena < remaining then [] else
      [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
      if arena < 16 then [] else
      [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]) m26 _
      simpa only [if_pos bad40, List.append_nil, List.append_assoc] using (append pref40 w40)
    · rw [if_neg fail]
      exact jumpPC _ _ _
  simp only [if_neg bad40] at w40
  let m44 := jump l.actualEntry m40 44
  have f44 : Stable s m44 := f40.jump _ _
  have pc44 : At l.actualEntry m44 44 := jumpPC _ _ _
  have pref44 := append pref40 w40
  have r40x5 : m40.regs.get? .x5 = some (high) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r36x5
  have r44x5 : m44.regs.get? .x5 = some (high) := (branchKeep (by decide) (by decide)).trans r40x5
  have r30x15 : m30.regs.get? .x15 = some (off) := advanceRead _ (by decide)
  have r32x15 : m32.regs.get? .x15 = some (off) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r30x15
  have r36x15 : m36.regs.get? .x15 = some (off) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r32x15
  have r40x15 : m40.regs.get? .x15 = some (off) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r36x15
  have r44x15 : m44.regs.get? .x15 = some (off) := (branchKeep (by decide) (by decide)).trans r40x15
  have w44 := site44 h f44.framed pc44 r44x5 r44x15
  have cond44 : branchCond (high) (off) .BLTU = decide (high < off) := rfl
  simp only [cond44, decide_eq_true_eq] at w44
  by_cases bad44 : high < off
  · simp only [if_pos bad44] at w44
    have fail : ¬ setupValid l s := by
      change ¬ (¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16))
      intro valid
      exact valid.2.1 bad44
    refine ⟨jump l.actualEntry m44 180, ?_, f44.jump _ _, cap.mem, ?_, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim⟩
    · change Executes l.actualEntry ([plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
      if high >>> 62 ≠ 0 then [] else
      [plain l.actualEntry 44 4] ++
      if high < off then [] else
      [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
      if avail < count then [] else
      [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
      if off < low then [] else
      [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
      if arena < remaining then [] else
      [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
      if arena < 16 then [] else
      [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]) m26 _
      simpa only [if_neg bad40, if_pos bad44, List.append_nil, List.append_assoc] using (append pref44 w44)
    · rw [if_neg fail]
      exact jumpPC _ _ _
  simp only [if_neg bad44] at w44
  let m48 := jump l.actualEntry m44 48
  have f48 : Stable s m48 := f44.jump _ _
  have pc48 : At l.actualEntry m48 48 := jumpPC _ _ _
  have pref48 := append pref44 w44
  have r48x5 : m48.regs.get? .x5 = some (high) := (branchKeep (by decide) (by decide)).trans r44x5
  have r48x15 : m48.regs.get? .x15 = some (off) := (branchKeep (by decide) (by decide)).trans r44x15
  let m52 := advance l.actualEntry m48 48 4 .x5 (avail)
  have f52 : Stable s m52 := f48.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc52 : At l.actualEntry m52 52 := advancePC _ _ _ _ _ _
  have w48 : Executes l.actualEntry [plain l.actualEntry 48 4] m48 m52 := site48 h f48.framed pc48 r48x5 r48x15
  have pref52 := append pref48 w48
  have r52x5 : m52.regs.get? .x5 = some (avail) := advanceRead _ (by decide)
  have r28x16 : m28.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r26x16
  have r30x16 : m30.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r28x16
  have r32x16 : m32.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r30x16
  have r36x16 : m36.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r32x16
  have r40x16 : m40.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r36x16
  have r44x16 : m44.regs.get? .x16 = some (count) := (branchKeep (by decide) (by decide)).trans r40x16
  have r48x16 : m48.regs.get? .x16 = some (count) := (branchKeep (by decide) (by decide)).trans r44x16
  have r52x16 : m52.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r48x16
  have w52 := site52 h f52.framed pc52 r52x5 r52x16
  have cond52 : branchCond (avail) (count) .BLTU = decide (avail < count) := rfl
  simp only [cond52, decide_eq_true_eq] at w52
  by_cases bad52 : avail < count
  · simp only [if_pos bad52] at w52
    have fail : ¬ setupValid l s := by
      change ¬ (¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16))
      intro valid
      exact valid.2.2.1 bad52
    refine ⟨jump l.actualEntry m52 180, ?_, f52.jump _ _, cap.mem, ?_, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim⟩
    · change Executes l.actualEntry ([plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
      if high >>> 62 ≠ 0 then [] else
      [plain l.actualEntry 44 4] ++
      if high < off then [] else
      [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
      if avail < count then [] else
      [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
      if off < low then [] else
      [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
      if arena < remaining then [] else
      [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
      if arena < 16 then [] else
      [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]) m26 _
      simpa only [if_neg bad40, if_neg bad44, if_pos bad52, List.append_nil, List.append_assoc] using (append pref52 w52)
    · rw [if_neg fail]
      exact jumpPC _ _ _
  simp only [if_neg bad52] at w52
  let m56 := jump l.actualEntry m52 56
  have f56 : Stable s m56 := f52.jump _ _
  have pc56 : At l.actualEntry m56 56 := jumpPC _ _ _
  have pref56 := append pref52 w52
  have r36x10 : m36.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r32x10
  have r40x10 : m40.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r36x10
  have r44x10 : m44.regs.get? .x10 = some (k.stream) := (branchKeep (by decide) (by decide)).trans r40x10
  have r48x10 : m48.regs.get? .x10 = some (k.stream) := (branchKeep (by decide) (by decide)).trans r44x10
  have r52x10 : m52.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r48x10
  have r56x10 : m56.regs.get? .x10 = some (k.stream) := (branchKeep (by decide) (by decide)).trans r52x10
  let m60 := advance l.actualEntry m56 56 4 .x6 (low)
  have f60 : Stable s m60 := f56.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc60 : At l.actualEntry m60 60 := advancePC _ _ _ _ _ _
  have loan56 : streamRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have align56 : k.stream.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have sc56 : ReadScope k (address k.stream 88) 8 :=
    scopeWord h.geometry loan56 align56 (by decide) (by change 88+8 ≤ 352; decide)
  have w56 : Executes l.actualEntry [readAt l.actualEntry 56 4 (address k.stream 88)] m56 m60 := by
    have w := site56 (loc := address k.stream 88) h f56.framed pc56 r56x10 rfl sc56
      (sc56.1.resolve_right (by decide)).2
    rw [mappedWordStable h f56.framed sc56] at w
    exact w
  have pref60 := append pref56 w56
  have r52x15 : m52.regs.get? .x15 = some (off) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r48x15
  have r56x15 : m56.regs.get? .x15 = some (off) := (branchKeep (by decide) (by decide)).trans r52x15
  have r60x15 : m60.regs.get? .x15 = some (off) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r56x15
  have r60x6 : m60.regs.get? .x6 = some (low) := advanceRead _ (by decide)
  have w60 := site60 h f60.framed pc60 r60x15 r60x6
  have cond60 : branchCond (off) (low) .BLTU = decide (off < low) := rfl
  simp only [cond60, decide_eq_true_eq] at w60
  by_cases bad60 : off < low
  · simp only [if_pos bad60] at w60
    have fail : ¬ setupValid l s := by
      change ¬ (¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16))
      intro valid
      exact valid.2.2.2.1 bad60
    refine ⟨jump l.actualEntry m60 180, ?_, f60.jump _ _, cap.mem, ?_, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim⟩
    · change Executes l.actualEntry ([plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
      if high >>> 62 ≠ 0 then [] else
      [plain l.actualEntry 44 4] ++
      if high < off then [] else
      [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
      if avail < count then [] else
      [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
      if off < low then [] else
      [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
      if arena < remaining then [] else
      [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
      if arena < 16 then [] else
      [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]) m26 _
      simpa only [if_neg bad40, if_neg bad44, if_neg bad52, if_pos bad60, List.append_nil, List.append_assoc] using (append pref60 w60)
    · rw [if_neg fail]
      exact jumpPC _ _ _
  simp only [if_neg bad60] at w60
  let m64 := jump l.actualEntry m60 64
  have f64 : Stable s m64 := f60.jump _ _
  have pc64 : At l.actualEntry m64 64 := jumpPC _ _ _
  have pref64 := append pref60 w60
  have r64x15 : m64.regs.get? .x15 = some (off) := (branchKeep (by decide) (by decide)).trans r60x15
  have r64x6 : m64.regs.get? .x6 = some (low) := (branchKeep (by decide) (by decide)).trans r60x6
  let m68 := advance l.actualEntry m64 64 4 .x15 (skip)
  have f68 : Stable s m68 := f64.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc68 : At l.actualEntry m68 68 := advancePC _ _ _ _ _ _
  have w64 : Executes l.actualEntry [plain l.actualEntry 64 4] m64 m68 := site64 h f64.framed pc64 r64x15 r64x6
  have pref68 := append pref64 w64
  have r56x5 : m56.regs.get? .x5 = some (avail) := (branchKeep (by decide) (by decide)).trans r52x5
  have r60x5 : m60.regs.get? .x5 = some (avail) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r56x5
  have r64x5 : m64.regs.get? .x5 = some (avail) := (branchKeep (by decide) (by decide)).trans r60x5
  have r68x5 : m68.regs.get? .x5 = some (avail) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r64x5
  have r68x15 : m68.regs.get? .x15 = some (skip) := advanceRead _ (by decide)
  let m70 := advance l.actualEntry m68 68 2 .x5 (remaining)
  have f70 : Stable s m70 := f68.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc70 : At l.actualEntry m70 70 := advancePC _ _ _ _ _ _
  have w68 : Executes l.actualEntry [plain l.actualEntry 68 2] m68 m70 := site68 h f68.framed pc68 r68x5 r68x15
  have pref70 := append pref68 w68
  have r32x13 : m32.regs.get? .x13 = some (arena) := advanceRead _ (by decide)
  have r36x13 : m36.regs.get? .x13 = some (arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r32x13
  have r40x13 : m40.regs.get? .x13 = some (arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r36x13
  have r44x13 : m44.regs.get? .x13 = some (arena) := (branchKeep (by decide) (by decide)).trans r40x13
  have r48x13 : m48.regs.get? .x13 = some (arena) := (branchKeep (by decide) (by decide)).trans r44x13
  have r52x13 : m52.regs.get? .x13 = some (arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r48x13
  have r56x13 : m56.regs.get? .x13 = some (arena) := (branchKeep (by decide) (by decide)).trans r52x13
  have r60x13 : m60.regs.get? .x13 = some (arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r56x13
  have r64x13 : m64.regs.get? .x13 = some (arena) := (branchKeep (by decide) (by decide)).trans r60x13
  have r68x13 : m68.regs.get? .x13 = some (arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r64x13
  have r70x13 : m70.regs.get? .x13 = some (arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r68x13
  have r70x5 : m70.regs.get? .x5 = some (remaining) := advanceRead _ (by decide)
  have w70 := site70 h f70.framed pc70 r70x13 r70x5
  have cond70 : branchCond (arena) (remaining) .BLTU = decide (arena < remaining) := rfl
  simp only [cond70, decide_eq_true_eq] at w70
  by_cases bad70 : arena < remaining
  · simp only [if_pos bad70] at w70
    have fail : ¬ setupValid l s := by
      change ¬ (¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16))
      intro valid
      exact valid.2.2.2.2.1 bad70
    refine ⟨jump l.actualEntry m70 180, ?_, f70.jump _ _, cap.mem, ?_, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim⟩
    · change Executes l.actualEntry ([plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
      if high >>> 62 ≠ 0 then [] else
      [plain l.actualEntry 44 4] ++
      if high < off then [] else
      [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
      if avail < count then [] else
      [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
      if off < low then [] else
      [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
      if arena < remaining then [] else
      [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
      if arena < 16 then [] else
      [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]) m26 _
      simpa only [if_neg bad40, if_neg bad44, if_neg bad52, if_neg bad60, if_pos bad70, List.append_nil, List.append_assoc] using (append pref70 w70)
    · rw [if_neg fail]
      exact jumpPC _ _ _
  simp only [if_neg bad70] at w70
  let m74 := jump l.actualEntry m70 74
  have f74 : Stable s m74 := f70.jump _ _
  have pc74 : At l.actualEntry m74 74 := jumpPC _ _ _
  have pref74 := append pref70 w70
  let m76 := advance l.actualEntry m74 74 2 .x6 (16)
  have f76 : Stable s m76 := f74.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc76 : At l.actualEntry m76 76 := advancePC _ _ _ _ _ _
  have w74 : Executes l.actualEntry [plain l.actualEntry 74 2] m74 m76 := site74 h f74.framed pc74
  have pref76 := append pref74 w74
  have r74x13 : m74.regs.get? .x13 = some (arena) := (branchKeep (by decide) (by decide)).trans r70x13
  have r76x13 : m76.regs.get? .x13 = some (arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r74x13
  have r76x6 : m76.regs.get? .x6 = some (16) := advanceRead _ (by decide)
  have w76 := site76 h f76.framed pc76 r76x13 r76x6
  have cond76 : branchCond (arena) (16) .BLTU = decide (arena < 16) := rfl
  simp only [cond76, decide_eq_true_eq] at w76
  by_cases bad76 : arena < 16
  · simp only [if_pos bad76] at w76
    have fail : ¬ setupValid l s := by
      change ¬ (¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16))
      intro valid
      exact valid.2.2.2.2.2 bad76
    refine ⟨jump l.actualEntry m76 180, ?_, f76.jump _ _, cap.mem, ?_, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim, fun good => (fail good).elim⟩
    · change Executes l.actualEntry ([plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
      if high >>> 62 ≠ 0 then [] else
      [plain l.actualEntry 44 4] ++
      if high < off then [] else
      [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
      if avail < count then [] else
      [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
      if off < low then [] else
      [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
      if arena < remaining then [] else
      [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
      if arena < 16 then [] else
      [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]) m26 _
      simpa only [if_neg bad40, if_neg bad44, if_neg bad52, if_neg bad60, if_neg bad70, if_pos bad76, List.append_nil, List.append_assoc] using (append pref76 w76)
    · rw [if_neg fail]
      exact jumpPC _ _ _
  simp only [if_neg bad76] at w76
  let m80 := jump l.actualEntry m76 80
  have f80 : Stable s m80 := f76.jump _ _
  have pc80 : At l.actualEntry m80 80 := jumpPC _ _ _
  have pref80 := append pref76 w76
  have r80x13 : m80.regs.get? .x13 = some (arena) := (branchKeep (by decide) (by decide)).trans r76x13
  have r80x6 : m80.regs.get? .x6 = some (16) := (branchKeep (by decide) (by decide)).trans r76x6
  let m84 := advance l.actualEntry m80 80 4 .x13 (arena - 16)
  have f84 : Stable s m84 := f80.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc84 : At l.actualEntry m84 84 := advancePC _ _ _ _ _ _
  have w80 : Executes l.actualEntry [plain l.actualEntry 80 4] m80 m84 := site80 h f80.framed pc80 r80x13 r80x6
  have pref84 := append pref80 w80
  have r60x10 : m60.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r56x10
  have r64x10 : m64.regs.get? .x10 = some (k.stream) := (branchKeep (by decide) (by decide)).trans r60x10
  have r68x10 : m68.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r64x10
  have r70x10 : m70.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r68x10
  have r74x10 : m74.regs.get? .x10 = some (k.stream) := (branchKeep (by decide) (by decide)).trans r70x10
  have r76x10 : m76.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r74x10
  have r80x10 : m80.regs.get? .x10 = some (k.stream) := (branchKeep (by decide) (by decide)).trans r76x10
  have r84x10 : m84.regs.get? .x10 = some (k.stream) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r80x10
  let m88 := advance l.actualEntry m84 84 4 .x17 (head)
  have f88 : Stable s m88 := f84.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc88 : At l.actualEntry m88 88 := advancePC _ _ _ _ _ _
  have loan84 : streamRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have align84 : k.stream.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have sc84 : ReadScope k (address k.stream 72) 8 :=
    scopeWord h.geometry loan84 align84 (by decide) (by change 72+8 ≤ 352; decide)
  have w84 : Executes l.actualEntry [readAt l.actualEntry 84 4 (address k.stream 72)] m84 m88 := by
    have w := site84 (loc := address k.stream 72) h f84.framed pc84 r84x10 rfl sc84
      (sc84.1.resolve_right (by decide)).2
    rw [mappedWordStable h f84.framed sc84] at w
    exact w
  have pref88 := append pref84 w84
  have r74x5 : m74.regs.get? .x5 = some (remaining) := (branchKeep (by decide) (by decide)).trans r70x5
  have r76x5 : m76.regs.get? .x5 = some (remaining) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r74x5
  have r80x5 : m80.regs.get? .x5 = some (remaining) := (branchKeep (by decide) (by decide)).trans r76x5
  have r84x5 : m84.regs.get? .x5 = some (remaining) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r80x5
  have r88x5 : m88.regs.get? .x5 = some (remaining) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r84x5
  let m90 := advance l.actualEntry m88 88 2 .x10 (remaining)
  have f90 : Stable s m90 := f88.advance _ _ _ _ _ (by simp [ScratchRegister])
  have pc90 : At l.actualEntry m90 90 := advancePC _ _ _ _ _ _
  have w88 : Executes l.actualEntry [plain l.actualEntry 88 2] m88 m90 := site88 h f88.framed pc88 r88x5
  have pref90 := append pref88 w88
  have r90x10 : m90.regs.get? .x10 = some (remaining) := advanceRead _ (by decide)
  have r26x11 : m26.regs.get? .x11 = some (k.arena) := (cap.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (reg_known (h.registers _ (by simp)))
  have r28x11 : m28.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r26x11
  have r30x11 : m30.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r28x11
  have r32x11 : m32.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r30x11
  have r36x11 : m36.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r32x11
  have r40x11 : m40.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r36x11
  have r44x11 : m44.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r40x11
  have r48x11 : m48.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r44x11
  have r52x11 : m52.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r48x11
  have r56x11 : m56.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r52x11
  have r60x11 : m60.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r56x11
  have r64x11 : m64.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r60x11
  have r68x11 : m68.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r64x11
  have r70x11 : m70.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r68x11
  have r74x11 : m74.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r70x11
  have r76x11 : m76.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r74x11
  have r80x11 : m80.regs.get? .x11 = some (k.arena) := (branchKeep (by decide) (by decide)).trans r76x11
  have r84x11 : m84.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r80x11
  have r88x11 : m88.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r84x11
  have r90x11 : m90.regs.get? .x11 = some (k.arena) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r88x11
  have r84x13 : m84.regs.get? .x13 = some (arena - 16) := advanceRead _ (by decide)
  have r88x13 : m88.regs.get? .x13 = some (arena - 16) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r84x13
  have r90x13 : m90.regs.get? .x13 = some (arena - 16) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r88x13
  have r28x14 : m28.regs.get? .x14 = some (k.dst + start) := advanceRead _ (by decide)
  have r30x14 : m30.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r28x14
  have r32x14 : m32.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r30x14
  have r36x14 : m36.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r32x14
  have r40x14 : m40.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r36x14
  have r44x14 : m44.regs.get? .x14 = some (k.dst + start) := (branchKeep (by decide) (by decide)).trans r40x14
  have r48x14 : m48.regs.get? .x14 = some (k.dst + start) := (branchKeep (by decide) (by decide)).trans r44x14
  have r52x14 : m52.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r48x14
  have r56x14 : m56.regs.get? .x14 = some (k.dst + start) := (branchKeep (by decide) (by decide)).trans r52x14
  have r60x14 : m60.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r56x14
  have r64x14 : m64.regs.get? .x14 = some (k.dst + start) := (branchKeep (by decide) (by decide)).trans r60x14
  have r68x14 : m68.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r64x14
  have r70x14 : m70.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r68x14
  have r74x14 : m74.regs.get? .x14 = some (k.dst + start) := (branchKeep (by decide) (by decide)).trans r70x14
  have r76x14 : m76.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r74x14
  have r80x14 : m80.regs.get? .x14 = some (k.dst + start) := (branchKeep (by decide) (by decide)).trans r76x14
  have r84x14 : m84.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r80x14
  have r88x14 : m88.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r84x14
  have r90x14 : m90.regs.get? .x14 = some (k.dst + start) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r88x14
  have r70x15 : m70.regs.get? .x15 = some (skip) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r68x15
  have r74x15 : m74.regs.get? .x15 = some (skip) := (branchKeep (by decide) (by decide)).trans r70x15
  have r76x15 : m76.regs.get? .x15 = some (skip) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r74x15
  have r80x15 : m80.regs.get? .x15 = some (skip) := (branchKeep (by decide) (by decide)).trans r76x15
  have r84x15 : m84.regs.get? .x15 = some (skip) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r80x15
  have r88x15 : m88.regs.get? .x15 = some (skip) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r84x15
  have r90x15 : m90.regs.get? .x15 = some (skip) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r88x15
  have r56x16 : m56.regs.get? .x16 = some (count) := (branchKeep (by decide) (by decide)).trans r52x16
  have r60x16 : m60.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r56x16
  have r64x16 : m64.regs.get? .x16 = some (count) := (branchKeep (by decide) (by decide)).trans r60x16
  have r68x16 : m68.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r64x16
  have r70x16 : m70.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r68x16
  have r74x16 : m74.regs.get? .x16 = some (count) := (branchKeep (by decide) (by decide)).trans r70x16
  have r76x16 : m76.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r74x16
  have r80x16 : m80.regs.get? .x16 = some (count) := (branchKeep (by decide) (by decide)).trans r76x16
  have r84x16 : m84.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r80x16
  have r88x16 : m88.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r84x16
  have r90x16 : m90.regs.get? .x16 = some (count) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r88x16
  have r88x17 : m88.regs.get? .x17 = some (head) := advanceRead _ (by decide)
  have r90x17 : m90.regs.get? .x17 = some (head) := (advanceKeep _ (by decide) (by decide) (by decide)).trans r88x17
  have good : setupValid l s := by
    change ¬ (high >>> 62 ≠ 0) ∧ ¬ (high < off) ∧ ¬ (avail < count) ∧ ¬ (off < low) ∧ ¬ (arena < remaining) ∧ ¬ (arena < 16)
    exact ⟨bad40, bad44, bad52, bad60, bad70, bad76⟩
  refine ⟨m90, ?_, f90, cap.mem, ?_, fun _ => r90x10, fun _ => r90x11, fun _ => r90x13, fun _ => r90x14, fun _ => r90x15, fun _ => r90x16, fun _ => r90x17⟩
  · change Executes l.actualEntry ([plain l.actualEntry 26 2, readAt l.actualEntry 28 2 (address k.request 0), readAt l.actualEntry 30 2 (address k.extents 0), readAt l.actualEntry 32 4 (address k.stream 96), plain l.actualEntry 36 4, plain l.actualEntry 40 4] ++
      if high >>> 62 ≠ 0 then [] else
      [plain l.actualEntry 44 4] ++
      if high < off then [] else
      [plain l.actualEntry 48 4, plain l.actualEntry 52 4] ++
      if avail < count then [] else
      [readAt l.actualEntry 56 4 (address k.stream 88), plain l.actualEntry 60 4] ++
      if off < low then [] else
      [plain l.actualEntry 64 4, plain l.actualEntry 68 2, plain l.actualEntry 70 4] ++
      if arena < remaining then [] else
      [plain l.actualEntry 74 2, plain l.actualEntry 76 4] ++
      if arena < 16 then [] else
      [plain l.actualEntry 80 4, readAt l.actualEntry 84 4 (address k.stream 72), plain l.actualEntry 88 2]) m26 _
    simpa only [if_neg bad40, if_neg bad44, if_neg bad52, if_neg bad60, if_neg bad70, if_neg bad76, List.append_assoc] using pref90
  · rw [if_pos good]
    exact pc90

end Quic.StreamRead.RISCV64
