import Proofs.QuicDropSpaceRecordsRISCV64Op

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Quic.CloseTimer.RISCV64 (add_immediate jump_link run_store_word)

theorem run66 (h : Grants g) (f : Frame g m) (pc : At g m 66)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [rd g.key 66 (slot g 120)]
      (assign g m 68 .x10 (g.word m (slot g 120))) := by
  let q := phase g m 68
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 28 (by decide) rfl (by decide) (by decide) 68 rfl (spot g 68) (t := put q .x10 (g.word m (slot g 120)))
  · exact loadStack h fq s2 15 (by decide) 120 rfl (rx 10) rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run68 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 68)
    (e10 : m.regs.get? .x10 = some x)
    (e25 : m.regs.get? .x25 = some y) :
    Chain g m [bare g.key 68]
      (assign g m 70 .x10 (x+y)) := by
  let q := phase g m 70
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  have s25 : q.regs.get? .x25 = some y := (read_put_other _ _ _ _ (by decide)).trans e25
  have r25 := x25 s25
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 29 (by decide) rfl (by decide) (by decide) 70 rfl (spot g 70) (t := put q .x10 (x+y))
  · exact aluAdd (rx 10) (rx 25) (rx 10) r10 r25 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run70 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 70)
    (e19 : m.regs.get? .x19 = some x) :
    Chain g m [bare g.key 70]
      (assign g m 72 .x19 (x + 1)) := by
  let q := phase g m 72
  have s19 : q.regs.get? .x19 = some x := (read_put_other _ _ _ _ (by decide)).trans e19
  have r19 := x19 s19
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 30 (by decide) rfl (by decide) (by decide) 72 rfl (spot g 72) (t := put q .x19 (x + 1))
  · exact add_immediate 1 (rx 19) (rx 19) _ r19 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run72 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 72)
    (e10 : m.regs.get? .x10 = some x)
    (ok : readable g (x+16) 8) (align : (x+16).toNat % 8 = 0) :
    Chain g m [rd g.key 72 (x+16)]
      (assign g m 76 .x20 (g.word m (x+16))) := by
  let q := phase g m 76
  have fq : Frame g q := f.set _ _ (by decide)
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  refine .next pc (by decide) (by decide) (by simp [accessAt,e10,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 31 (by decide) rfl (by decide) (by decide) 76 rfl (spot g 76) (t := put q .x20 (g.word m (x+16)))
  · exact loadAt h fq 16 (rx 10) (rx 20) r10 ok align rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run76 (h : Grants g) (f : Frame g m) (pc : At g m 76) :
    Chain g m [bare g.key 76]
      (assign g m 80 .x6 16777216) := by
  let q := phase g m 80
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 32 (by decide) rfl (by decide) (by decide) 80 rfl (spot g 80) (t := put q .x6 16777216)
  · rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run80 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 80)
    (e20 : m.regs.get? .x20 = some x)
    (e6 : m.regs.get? .x6 = some y) :
    Chain g m [bare g.key 80]
      (assign g m 84 .x5 (x &&& y)) := by
  let q := phase g m 84
  have s20 : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans e20
  have r20 := x20 s20
  have s6 : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans e6
  have r6 := x6 s6
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 33 (by decide) rfl (by decide) (by decide) 84 rfl (spot g 84) (t := put q .x5 (x &&& y))
  · exact aluAnd (rx 20) (rx 6) (rx 5) r20 r6 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run88 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 88)
    (e20 : m.regs.get? .x20 = some x) :
    Chain g m [bare g.key 88]
      (assign g m 92 .x5 (x >>> (16 : Nat))) := by
  let q := phase g m 92
  have s20 : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans e20
  have r20 := x20 s20
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 35 (by decide) rfl (by decide) (by decide) 92 rfl (spot g 92) (t := put q .x5 (x >>> (16 : Nat)))
  · change (execute_SHIFTIOP 16 (rx 20) (rx 5) .SRLI).run q = _
    simp only [execute_SHIFTIOP,run_bind,r20,run_pure]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run92 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 92)
    (e5 : m.regs.get? .x5 = some x) :
    Chain g m [bare g.key 92]
      (assign g m 96 .x5 (x &&& 255)) := by
  let q := phase g m 96
  have s5 : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans e5
  have r5 := x5 s5
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 36 (by decide) rfl (by decide) (by decide) 96 rfl (spot g 96) (t := put q .x5 (x &&& 255))
  · change (execute_ITYPE 255 (rx 5) (rx 5) .ANDI).run q = _
    simp only [execute_ITYPE,run_bind,r5,run_pure]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run100 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 100)
    (e20 : m.regs.get? .x20 = some x) :
    Chain g m [bare g.key 100]
      (assign g m 102 .x5 x) := by
  let q := phase g m 102
  have s20 : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans e20
  have r20 := x20 s20
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 38 (by decide) rfl (by decide) (by decide) 102 rfl (spot g 102) (t := put q .x5 x)
  · exact move_into (rx 20) (rx 5) x r20 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run102 (h : Grants g) (f : Frame g m) (pc : At g m 102) :
    Chain g m [bare g.key 102]
      (assign g m 106 .x31 0xffffffffff000000) := by
  let q := phase g m 106
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 39 (by decide) rfl (by decide) (by decide) 106 rfl (spot g 106) (t := put q .x31 0xffffffffff000000)
  · rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run106 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 106)
    (e31 : m.regs.get? .x31 = some x) :
    Chain g m [bare g.key 106]
      (assign g m 108 .x31 (x + (-1))) := by
  let q := phase g m 108
  have s31 : q.regs.get? .x31 = some x := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 40 (by decide) rfl (by decide) (by decide) 108 rfl (spot g 108) (t := put q .x31 (x + (-1)))
  · exact add_immediate (-1) (rx 31) (rx 31) _ r31 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run108 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 108)
    (e5 : m.regs.get? .x5 = some x)
    (e31 : m.regs.get? .x31 = some y) :
    Chain g m [bare g.key 108]
      (assign g m 112 .x5 (x &&& y)) := by
  let q := phase g m 112
  have s5 : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans e5
  have r5 := x5 s5
  have s31 : q.regs.get? .x31 = some y := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 41 (by decide) rfl (by decide) (by decide) 112 rfl (spot g 112) (t := put q .x5 (x &&& y))
  · exact aluAnd (rx 5) (rx 31) (rx 5) r5 r31 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run112 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 112)
    (e10 : m.regs.get? .x10 = some x)
    (e5 : m.regs.get? .x5 = some y)
    (ok : writer g (x+16)) (align : (x+16).toNat % 8 = 0) :
    Chain g m [wr g.key 112 (x+16)]
      (put (patchWord (phase g m 116) (g.phys (x+16)) y) .PC (spot g 116)) := by
  let q := phase g m 116
  have fq : Frame g q := f.set _ _ (by decide)
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  have s5 : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans e5
  have r5 := x5 s5
  refine .next pc (by decide) (by decide) (by simp [accessAt,e10,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 42 (by decide) rfl (by decide) (by decide) 116 rfl (spot g 116) (t := patchWord q (g.phys (x+16)) y)
  · exact run_store_word (rx 5) 16 (h.word q fq (x+16) ok) align (rx 10) r10 rfl r5
  · rw [wordRegs]; exact read_put _ _ _

theorem run116 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 116)
    (e20 : m.regs.get? .x20 = some x) :
    Chain g m [bare g.key 116]
      (assign g m 120 .x5 (x >>> (24 : Nat))) := by
  let q := phase g m 120
  have s20 : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans e20
  have r20 := x20 s20
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 43 (by decide) rfl (by decide) (by decide) 120 rfl (spot g 120) (t := put q .x5 (x >>> (24 : Nat)))
  · change (execute_SHIFTIOP 24 (rx 20) (rx 5) .SRLI).run q = _
    simp only [execute_SHIFTIOP,run_bind,r20,run_pure]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run120 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 120)
    (e5 : m.regs.get? .x5 = some x) :
    Chain g m [bare g.key 120]
      (assign g m 124 .x5 (x &&& 4)) := by
  let q := phase g m 124
  have s5 : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans e5
  have r5 := x5 s5
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 44 (by decide) rfl (by decide) (by decide) 124 rfl (spot g 124) (t := put q .x5 (x &&& 4))
  · change (execute_ITYPE 4 (rx 5) (rx 5) .ANDI).run q = _
    simp only [execute_ITYPE,run_bind,r5,run_pure]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.DropSpaceRecords.RISCV64
