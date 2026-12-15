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

theorem run80 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 80)
    (e10 : m.regs.get? .x10 = some x)
    (e15 : m.regs.get? .x15 = some y) :
    Chain g m [bare g.key 80]
      (assign g m 84 .x16 (x+y)) := by
  let q := phase g m 84
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  have s15 : q.regs.get? .x15 = some y := (read_put_other _ _ _ _ (by decide)).trans e15
  have r15 := x15 s15
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 34 (by decide) rfl (by decide) (by decide) 84 rfl (spot g 84) (t := put q .x16 (x+y))
  · exact aluAdd (rx 10) (rx 15) (rx 16) r10 r15 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run88 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 88)
    (e14 : m.regs.get? .x14 = some x)
    (e15 : m.regs.get? .x15 = some y) :
    Chain g m [bare g.key 88]
      (assign g m 92 .x17 (x+y)) := by
  let q := phase g m 92
  have s14 : q.regs.get? .x14 = some x := (read_put_other _ _ _ _ (by decide)).trans e14
  have r14 := x14 s14
  have s15 : q.regs.get? .x15 = some y := (read_put_other _ _ _ _ (by decide)).trans e15
  have r15 := x15 s15
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 36 (by decide) rfl (by decide) (by decide) 92 rfl (spot g 92) (t := put q .x17 (x+y))
  · exact aluAdd (rx 14) (rx 15) (rx 17) r14 r15 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run96 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 96)
    (e15 : m.regs.get? .x15 = some x) :
    Chain g m [bare g.key 96]
      (assign g m 98 .x15 (x + 1)) := by
  let q := phase g m 98
  have s15 : q.regs.get? .x15 = some x := (read_put_other _ _ _ _ (by decide)).trans e15
  have r15 := x15 s15
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 38 (by decide) rfl (by decide) (by decide) 98 rfl (spot g 98) (t := put q .x15 (x + 1))
  · exact add_immediate 1 (rx 15) (rx 15) _ r15 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run102 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 102)
    (e14 : m.regs.get? .x14 = some x) :
    Chain g m [bare g.key 102]
      (assign g m 104 .x10 x) := by
  let q := phase g m 104
  have s14 : q.regs.get? .x14 = some x := (read_put_other _ _ _ _ (by decide)).trans e14
  have r14 := x14 s14
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 40 (by decide) rfl (by decide) (by decide) 104 rfl (spot g 104) (t := put q .x10 x)
  · exact move_into (rx 14) (rx 10) x r14 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run104 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 104)
    (e14 : m.regs.get? .x14 = some x) :
    Chain g m [bare g.key 104]
      (assign g m 108 .x11 (x + 8)) := by
  let q := phase g m 108
  have s14 : q.regs.get? .x14 = some x := (read_put_other _ _ _ _ (by decide)).trans e14
  have r14 := x14 s14
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 41 (by decide) rfl (by decide) (by decide) 108 rfl (spot g 108) (t := put q .x11 (x + 8))
  · exact add_immediate 8 (rx 14) (rx 11) _ r14 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run108 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 108)
    (e14 : m.regs.get? .x14 = some x) :
    Chain g m [bare g.key 108]
      (assign g m 112 .x12 (x + 16)) := by
  let q := phase g m 112
  have s14 : q.regs.get? .x14 = some x := (read_put_other _ _ _ _ (by decide)).trans e14
  have r14 := x14 s14
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 42 (by decide) rfl (by decide) (by decide) 112 rfl (spot g 112) (t := put q .x12 (x + 16))
  · exact add_immediate 16 (rx 14) (rx 12) _ r14 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run112 (h : Grants g) (f : Frame g m) (pc : At g m 112) :
    Chain g m [bare g.key 112]
      (put (put (put (phase g m 116) .nextPC g.leaf) .x1 (spot g 116)) .PC g.leaf) := by
  let q := phase g m 116
  have fq : Frame g q := f.set _ _ (by decide)
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 43 (by decide) rfl (by decide) (by decide) 116 rfl g.leaf (t := put (put q .nextPC g.leaf) .x1 (spot g 116))
  · have link : spot g 112 + ((-48144 : BitVec 21).signExtend 64) = g.leaf := by
      rw [linked h]
      change g.base + 112#64 + (-48144#64) = _
      bv_omega
    have even := h.leafAligned
    rw [← link] at even
    have e := jump_link (-48144) (spot g 112) (spot g 116) (s := q)
      ((read_put_other _ _ _ _ (by decide)).trans pc) (read_put _ _ _) even (h.zca q fq)
    rw [link] at e
    exact e
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.V2.RISCV64
