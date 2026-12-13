import Proofs.QuicStreamReadRVByte

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def selectTrace (b skip count len : Word) : List Access :=
  [plain b 134 4] ++
    if len ≤ skip then [plain b 174 2, plain b 176 2]
    else [plain b 138 4] ++
      if count = 0 then [] else [plain b 142 2, plain b 144 2, plain b 146 2]

def selectExit (skip count len : Word) : Nat :=
  if len ≤ skip ∨ count = 0 then 90 else 148

structure SelectResult (b : Word) (s : Guest) (m t : RAMMachine)
    (pointer dst skip count len : Word) : Prop where
  info : Stable s t
  pc : At b t (selectExit skip count len)
  mem : t.mem = m.mem
  kept : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x6 → r ≠ .x12 → r ≠ .x15 →
    t.regs.get? r = m.regs.get? r
  skipReg : t.regs.get? .x15 = some (if len ≤ skip then skip - len else skip)
  byteReady : ¬ len ≤ skip → count ≠ 0 →
    ByteReady b s t (pointer + 16 + skip) dst count (len - skip)

theorem selectWalk {l : Load .linuxRV} {s : Guest} {m : RAMMachine}
    {pointer dst skip count len : Word} (h : Loaded l s) (info : Stable s m)
    (pc : At l.actualEntry m 134)
    (pointerReg : m.regs.get? .x6 = some pointer)
    (dstReg : m.regs.get? .x14 = some dst)
    (skipReg : m.regs.get? .x15 = some skip)
    (countReg : m.regs.get? .x16 = some count)
    (lenReg : m.regs.get? .x12 = some len) :
    ∃ t, Executes l.actualEntry (selectTrace l.actualEntry skip count len) m t ∧
      SelectResult l.actualEntry s m t pointer dst skip count len := by
  let b := l.actualEntry
  have w134 := site134 h info.framed pc skipReg lenReg
  have cond134 : branchCond skip len .BGEU = decide (len ≤ skip) := rfl
  simp only [cond134, decide_eq_true_eq] at w134
  by_cases skipped : len ≤ skip
  · simp only [if_pos skipped] at w134
    let m174 := jump b m 174
    let m176 := advance b m174 174 2 .x15 (skip-len)
    have f174 := info.jump b 174
    have f176 : Stable s m176 := f174.advance _ _ _ _ _ (by simp [ScratchRegister])
    have w174 : Executes b [plain b 174 2] m174 m176 :=
      site174 h f174.framed (jumpPC _ _ _)
        ((branchKeep (by decide) (by decide)).trans skipReg)
        ((branchKeep (by decide) (by decide)).trans lenReg)
    have w176 := site176 h f176.framed (advancePC _ _ _ _ _ _)
    refine ⟨jump b m176 90, ?_, f176.jump _ _, ?_, rfl, ?_, ?_, fun n => (n skipped).elim⟩
    · simpa only [selectTrace, if_pos skipped, List.append_assoc] using append w134 (append w174 w176)
    · rw [selectExit, if_pos (Or.inl skipped)]
      exact jumpPC _ _ _
    · intro r p n _ _ x15
      exact (branchKeep p n).trans ((advanceKeep _ p n x15).trans (branchKeep p n))
    · rw [if_pos skipped]
      exact (branchKeep (by decide) (by decide)).trans (advanceRead _ (by decide))
  simp only [if_neg skipped] at w134
  let m138 := jump b m 138
  have f138 := info.jump b 138
  have w138 := site138 h f138.framed (jumpPC _ _ _) ((branchKeep (by decide) (by decide)).trans countReg)
  have cond138 : branchCond count 0 .BEQ = decide (count = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchCond]
  simp only [cond138, decide_eq_true_eq] at w138
  have pref := append w134 w138
  by_cases empty : count = 0
  · simp only [if_pos empty] at pref
    refine ⟨jump b m138 90, ?_, f138.jump _ _, ?_, rfl, ?_, ?_, fun _ n => (n empty).elim⟩
    · simpa only [selectTrace, if_neg skipped, if_pos empty, List.append_nil] using pref
    · rw [selectExit, if_pos (Or.inr empty)]
      exact jumpPC _ _ _
    · intro r p n _ _ _
      exact (branchKeep p n).trans (branchKeep p n)
    · rw [if_neg skipped]
      exact (branchKeep (by decide) (by decide)).trans ((branchKeep (by decide) (by decide)).trans skipReg)
  simp only [if_neg empty] at pref
  let m142 := jump b m138 142
  let m144 := advance b m142 142 2 .x6 (pointer+16)
  let m146 := advance b m144 144 2 .x6 (pointer+16+skip)
  let m148 := advance b m146 146 2 .x12 (len-skip)
  have f142 := f138.jump b 142
  have f144 : Stable s m144 := f142.advance _ _ _ _ _ (by simp [ScratchRegister])
  have f146 : Stable s m146 := f144.advance _ _ _ _ _ (by simp [ScratchRegister])
  have f148 : Stable s m148 := f146.advance _ _ _ _ _ (by simp [ScratchRegister])
  have keep142 (r : Register) (p : r ≠ .PC) (n : r ≠ .nextPC) :
      m142.regs.get? r = m.regs.get? r :=
    (branchKeep p n).trans (branchKeep p n)
  have w142 : Executes b [plain b 142 2] m142 m144 :=
    site142 h f142.framed (jumpPC _ _ _) ((keep142 _ (by decide) (by decide)).trans pointerReg)
  have skip146 : m146.regs.get? .x15 = some skip :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans
      ((advanceKeep _ (by decide) (by decide) (by decide)).trans
        ((keep142 _ (by decide) (by decide)).trans skipReg))
  have w144 : Executes b [plain b 144 2] m144 m146 :=
    site144 h f144.framed (advancePC _ _ _ _ _ _) (advanceRead _ (by decide))
      ((advanceKeep _ (by decide) (by decide) (by decide)).trans
        ((keep142 _ (by decide) (by decide)).trans skipReg))
  have len146 : m146.regs.get? .x12 = some len :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans
      ((advanceKeep _ (by decide) (by decide) (by decide)).trans
        ((keep142 _ (by decide) (by decide)).trans lenReg))
  have w146 : Executes b [plain b 146 2] m146 m148 :=
    site146 h f146.framed (advancePC _ _ _ _ _ _) len146 skip146
  have pc148 : At b m148 148 := advancePC _ _ _ _ _ _
  have keep148 (r : Register) (p : r ≠ .PC) (n : r ≠ .nextPC) (x6 : r ≠ .x6) (x12 : r ≠ .x12) :
      m148.regs.get? r = m.regs.get? r :=
    (advanceKeep _ p n x12).trans
      ((advanceKeep _ p n x6).trans ((advanceKeep _ p n x6).trans (keep142 r p n)))
  refine ⟨m148, ?_, f148, ?_, rfl, fun r p n x6 x12 _ => keep148 r p n x6 x12, ?_, ?_⟩
  · simpa only [selectTrace, if_neg empty, if_neg skipped, List.append_assoc] using
      append pref (append w142 (append w144 w146))
  · rw [selectExit, if_neg (fun z => z.elim skipped empty)]
    exact pc148
  · rw [if_neg skipped]
    exact (advanceKeep _ (by decide) (by decide) (by decide)).trans skip146
  · intro _ _
    exact ⟨f148, pc148, (advanceKeep _ (by decide) (by decide) (by decide)).trans (advanceRead _ (by decide)),
      (keep148 _ (by decide) (by decide) (by decide) (by decide)).trans dstReg,
      (keep148 _ (by decide) (by decide) (by decide) (by decide)).trans countReg, advanceRead _ (by decide)⟩

end Quic.StreamRead.RISCV64
