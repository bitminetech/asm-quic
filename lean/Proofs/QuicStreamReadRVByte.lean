import Proofs.QuicStreamReadRVHeader

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def byteTrace (b src dst count : Word) : List Access :=
  [readAt b 148 4 src 1, writeAt b 152 4 dst, plain b 156 2, plain b 158 2,
    plain b 160 2, plain b 162 4] ++
    if count - 1 = 0 then [] else [plain b 166 2, plain b 168 2]

def byteExit (count length : Word) : Nat :=
  if count - 1 = 0 then 170 else if length - 1 = 0 then 170 else 148

structure ByteReady (b : Word) (s : Guest) (m : RAMMachine) (src dst count length : Word) : Prop where
  info : Stable s m
  pc : At b m 148
  src : m.regs.get? .x6 = some src
  dst : m.regs.get? .x14 = some dst
  count : m.regs.get? .x16 = some count
  len : m.regs.get? .x12 = some length

structure ByteResult (b : Word) (s : Guest) (m t : RAMMachine) (src dst count length : Word) : Prop where
  info : Stable s t
  pc : At b t (byteExit count length)
  srcReg : t.regs.get? .x6 = some (src + 1)
  dstReg : t.regs.get? .x14 = some (dst + 1)
  countReg : t.regs.get? .x16 = some (count - 1)
  len : count - 1 ≠ 0 → t.regs.get? .x12 = some (length - 1)
  keep : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x12 →
    r ≠ .x14 → r ≠ .x16 → t.regs.get? r = m.regs.get? r
  mem : t.mem = (patchRAM m (s.physicalAt dst) (liveByte s s.machine src)).mem

theorem byteWalk {l : Load .linuxRV} {s : Guest} {m : RAMMachine}
    {src dst count length : Word} (h : Loaded l s)
    (ready : ByteReady l.actualEntry s m src dst count length)
    (source : ReadScope (key l s) src 1) (target : (destinationRegion (key l s)).Contains dst) :
    ∃ t, Executes l.actualEntry (byteTrace l.actualEntry src dst count) m t ∧
      ByteResult l.actualEntry s m t src dst count length := by
  let b := l.actualEntry
  let byte := liveByte s s.machine src
  let wide := byte.setWidth 64
  have same : mappedBytes (view s m) src 1 = byte := by
    rw [mappedWidthOne]
    apply liveByte_stable ready.info.framed
    simpa only [address_zero] using h.protectedRead src 1 source 0 (by decide)
  let m152 := advance b m 148 4 .x5 wide
  have f152 : Stable s m152 := ready.info.advance _ _ _ _ _ (by simp [ScratchRegister])
  have w148 : Executes b [readAt b 148 4 src 1] m m152 := by
    have w := site148 (loc := src) h ready.info.framed ready.pc ready.src (by simp) source
    rw [same] at w
    exact w
  let changed := patchRAM m152 (s.physicalAt dst) byte
  let m156 := jump b changed 156
  have f156 : Stable s m156 := (f152.patch h dst byte target).jump b 156
  have r152dst : m152.regs.get? .x14 = some dst :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans ready.dst
  have low : wide.setWidth 8 = byte := by simp [wide]
  have w152 : Executes b [writeAt b 152 4 dst] m152 m156 := by
    have value : m152.regs.get? .x5 = some wide := advanceRead _ (by decide)
    have w := site152 (loc := dst) h f152.framed (advancePC _ _ _ _ _ _) r152dst value (by simp) target
    rw [low] at w
    exact w
  have keep156 (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (x5 : r ≠ .x5) :
      m156.regs.get? r = m.regs.get? r :=
    (branchKeep pc next).trans (advanceKeep _ pc next x5)
  let m158 := advance b m156 156 2 .x6 (src+1)
  have f158 : Stable s m158 := f156.advance _ _ _ _ _ (by simp [ScratchRegister])
  have w156 : Executes b [plain b 156 2] m156 m158 :=
    site156 h f156.framed (jumpPC _ _ _) ((keep156 _ (by decide) (by decide) (by decide)).trans ready.src)
  let m160 := advance b m158 158 2 .x14 (dst+1)
  have f160 : Stable s m160 := f158.advance _ _ _ _ _ (by simp [ScratchRegister])
  have r158dst : m158.regs.get? .x14 = some dst :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans
      ((keep156 _ (by decide) (by decide) (by decide)).trans ready.dst)
  have w158 : Executes b [plain b 158 2] m158 m160 :=
    site158 h f158.framed (advancePC _ _ _ _ _ _) r158dst
  let m162 := advance b m160 160 2 .x16 (count-1)
  have f162 : Stable s m162 := f160.advance _ _ _ _ _ (by simp [ScratchRegister])
  have r160count : m160.regs.get? .x16 = some count :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans
      ((advanceKeep _ (by decide) (by decide) (by decide)).trans
        ((keep156 _ (by decide) (by decide) (by decide)).trans ready.count))
  have w160 : Executes b [plain b 160 2] m160 m162 := by
    change Executes b [plain b 160 2] m160 (advance b m160 160 2 .x16 (count-1))
    rw [BitVec.sub_eq_add_neg]
    exact site160 h f160.framed (advancePC _ _ _ _ _ _) r160count
  have r162count : m162.regs.get? .x16 = some (count-1) := advanceRead _ (by decide)
  have w162 := site162 h f162.framed (advancePC _ _ _ _ _ _) r162count
  have cond162 : branchCond (count-1) 0 .BEQ = decide (count-1 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchCond]
  simp only [cond162, decide_eq_true_eq] at w162
  have pref := append w148 (append w152 (append w156 (append w158 (append w160 w162))))
  have r162src : m162.regs.get? .x6 = some (src+1) :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans
      ((advanceKeep _ (by decide) (by decide) (by decide)).trans (advanceRead _ (by decide)))
  have r162dst : m162.regs.get? .x14 = some (dst+1) :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans (advanceRead _ (by decide))
  have keep162 (r : Register) (pc : r ≠ .PC) (n : r ≠ .nextPC)
      (x5 : r ≠ .x5) (x6 : r ≠ .x6) (x14 : r ≠ .x14) (x16 : r ≠ .x16) :
      m162.regs.get? r = m.regs.get? r :=
    (advanceKeep _ pc n x16).trans ((advanceKeep _ pc n x14).trans
      ((advanceKeep _ pc n x6).trans (keep156 r pc n x5)))
  by_cases done : count - 1 = 0
  · refine ⟨jump b m162 170, ?_, f162.jump _ _, ?_, ?_, ?_, ?_, fun n => (n done).elim, ?_, rfl⟩
    · simpa only [byteTrace, if_pos done, List.append_nil, List.append_assoc] using pref
    · rw [byteExit, if_pos done]
      exact jumpPC _ _ _
    · exact (branchKeep (by decide) (by decide)).trans r162src
    · exact (branchKeep (by decide) (by decide)).trans r162dst
    · exact (branchKeep (by decide) (by decide)).trans r162count
    · intro r pc n x5 x6 _ x14 x16
      exact (branchKeep pc n).trans (keep162 r pc n x5 x6 x14 x16)
  simp only [if_neg done] at pref
  let m166 := jump b m162 166
  let m168 := advance b m166 166 2 .x12 (length-1)
  have f166 : Stable s m166 := f162.jump _ _
  have f168 : Stable s m168 := f166.advance _ _ _ _ _ (by simp [ScratchRegister])
  have len166 : m166.regs.get? .x12 = some length :=
    (branchKeep (by decide) (by decide)).trans
      ((keep162 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.len)
  have w166 : Executes b [plain b 166 2] m166 m168 := by
    change Executes b [plain b 166 2] m166 (advance b m166 166 2 .x12 (length-1))
    rw [BitVec.sub_eq_add_neg]
    exact site166 h f166.framed (jumpPC _ _ _) len166
  have len168 : m168.regs.get? .x12 = some (length-1) := advanceRead _ (by decide)
  have w168 := site168 h f168.framed (advancePC _ _ _ _ _ _) len168
  have cond168 : branchCond (length-1) 0 .BNE = decide (length-1 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchCond, bne_iff_ne]
  simp only [cond168, decide_eq_true_eq] at w168
  let out := jump b m168 (if length - 1 ≠ 0 then 148 else 170)
  have finalPC : At b out (byteExit count length) := by
    by_cases e : length - 1 = 0
    · simpa only [byteExit, out, if_neg done, if_pos e, if_neg (not_not_intro e)] using jumpPC b m168 170
    · simpa only [byteExit, out, if_neg done, if_neg e, if_pos e] using jumpPC b m168 148
  have kept (r : Register) (pc : r ≠ .PC) (n : r ≠ .nextPC) (x12 : r ≠ .x12) :
      out.regs.get? r = m162.regs.get? r :=
    (branchKeep pc n).trans ((advanceKeep _ pc n x12).trans (branchKeep pc n))
  refine ⟨out, ?_, f168.jump _ _, finalPC, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa only [byteTrace, if_neg done, List.append_assoc] using append pref (append w166 w168)
  · exact (kept _ (by decide) (by decide) (by decide)).trans r162src
  · exact (kept _ (by decide) (by decide) (by decide)).trans r162dst
  · exact (kept _ (by decide) (by decide) (by decide)).trans r162count
  · intro _
    exact (branchKeep (by decide) (by decide)).trans len168
  · intro r pc n x5 x6 x12 x14 x16
    exact (kept r pc n x12).trans (keep162 r pc n x5 x6 x14 x16)

end Quic.StreamRead.RISCV64
