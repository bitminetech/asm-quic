import Proofs.QuicV2RISCV64Step

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}
open Quic.CloseTimer.RISCV64 (add_immediate jump_link run_store_word)

theorem run28 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 28)
    (e10 : m.regs.get? .x10 = some x) :
    Chain g m [bare g.key 28]
      (assign g m 30 .x9 x) := by
  let q := phase g m 30
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 14 (by decide) rfl (by decide) (by decide) 30 rfl (spot g 30) (t := put q .x9 x)
  · exact move_into (rx 10) (rx 9) x r10 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run30 (h : Grants g) (f : Frame g m) (pc : At g m 30)
    (e11 : m.regs.get? .x11 = some g.count) :
    Chain g m [rd g.key 30 g.count]
      (assign g m 34 .x18 g.n) := by
  let q := phase g m 34
  have fq : Frame g q := f.set _ _ (by decide)
  have s11 : q.regs.get? .x11 = some g.count := (read_put_other _ _ _ _ (by decide)).trans e11
  have r11 := x11 s11
  refine .next pc (by decide) (by decide) (by simp [accessAt,e11,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 15 (by decide) rfl (by decide) (by decide) 34 rfl (spot g 34) (t := put q .x18 g.n)
  · have align : g.count.toNat % 8 = 0 := (h.owned.inputs ⟨g.count,8⟩ (.head _)).2.1
    have loaded := safeLoad h fq (off := 0#64) (rx 11) r11 (.inl ⟨BitVec.add_zero _,rfl⟩)
      (by rw [BitVec.add_zero]; exact align)
    rw [BitVec.add_zero,fq.count h] at loaded
    exact load_word_into (rx 11) (rx 18) _ loaded rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run34 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 34)
    (e18 : m.regs.get? .x18 = some x)
    (e9 : m.regs.get? .x9 = some y) :
    Chain g m [bare g.key 34]
      (assign g m 36 .x18 (x+y)) := by
  let q := phase g m 36
  have s18 : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans e18
  have r18 := x18 s18
  have s9 : q.regs.get? .x9 = some y := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 16 (by decide) rfl (by decide) (by decide) 36 rfl (spot g 36) (t := put q .x18 (x+y))
  · exact aluAdd (rx 18) (rx 9) (rx 18) r18 r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run36 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 36)
    (e12 : m.regs.get? .x12 = some x) :
    Chain g m [bare g.key 36]
      (assign g m 38 .x19 x) := by
  let q := phase g m 38
  have s12 : q.regs.get? .x12 = some x := (read_put_other _ _ _ _ (by decide)).trans e12
  have r12 := x12 s12
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 17 (by decide) rfl (by decide) (by decide) 38 rfl (spot g 38) (t := put q .x19 x)
  · exact move_into (rx 12) (rx 19) x r12 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run38 (h : Grants g) (f : Frame g m) (pc : At g m 38)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [bare g.key 38]
      (assign g m 40 .x12 (g.fp + 128)) := by
  let q := phase g m 40
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 18 (by decide) rfl (by decide) (by decide) 40 rfl (spot g 40) (t := put q .x12 (g.fp + 128))
  · exact add_immediate 128 (rx 2) (rx 12) _ r2 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run40 (h : Grants g) (f : Frame g m) (pc : At g m 40) :
    Chain g m [bare g.key 40]
      (put (put (put (phase g m 44) .nextPC g.leaf) .x1 (spot g 44)) .PC g.leaf) := by
  let q := phase g m 44
  have fq : Frame g q := f.set _ _ (by decide)
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 19 (by decide) rfl (by decide) (by decide) 44 rfl g.leaf (t := put (put q .nextPC g.leaf) .x1 (spot g 44))
  · have link : spot g 40 + ((-48072 : BitVec 21).signExtend 64) = g.leaf := by
      rw [linked h]
      change g.base + 40#64 + (-48072#64) = _
      bv_omega
    have even := h.leafAligned
    rw [← link] at even
    have e := jump_link (-48072) (spot g 40) (spot g 44) (s := q)
      ((read_put_other _ _ _ _ (by decide)).trans pc) (read_put _ _ _) even (h.zca q fq)
    rw [link] at e
    exact e
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.V2.RISCV64
