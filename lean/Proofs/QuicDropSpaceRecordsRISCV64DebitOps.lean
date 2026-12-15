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

theorem run128 (h : Grants g) (f : Frame g m) (pc : At g m 128) :
    Chain g m [bare g.key 128]
      (assign g m 130 .x6 65536) := by
  let q := phase g m 130
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 46 (by decide) rfl (by decide) (by decide) 130 rfl (spot g 130) (t := put q .x6 65536)
  · rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run130 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 130)
    (e6 : m.regs.get? .x6 = some x) :
    Chain g m [bare g.key 130]
      (assign g m 132 .x6 (x + (-1))) := by
  let q := phase g m 132
  have s6 : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans e6
  have r6 := x6 s6
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 47 (by decide) rfl (by decide) (by decide) 132 rfl (spot g 132) (t := put q .x6 (x + (-1)))
  · exact add_immediate (-1) (rx 6) (rx 6) _ r6 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run132 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 132)
    (e20 : m.regs.get? .x20 = some x)
    (e6 : m.regs.get? .x6 = some y) :
    Chain g m [bare g.key 132]
      (assign g m 136 .x5 (x &&& y)) := by
  let q := phase g m 136
  have s20 : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans e20
  have r20 := x20 s20
  have s6 : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans e6
  have r6 := x6 s6
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 48 (by decide) rfl (by decide) (by decide) 136 rfl (spot g 136) (t := put q .x5 (x &&& y))
  · exact aluAnd (rx 20) (rx 6) (rx 5) r20 r6 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run136 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 136)
    (e9 : m.regs.get? .x9 = some x) :
    Chain g m [bare g.key 136]
      (assign g m 140 .x31 (x + 2047)) := by
  let q := phase g m 140
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 49 (by decide) rfl (by decide) (by decide) 140 rfl (spot g 140) (t := put q .x31 (x + 2047))
  · exact add_immediate 2047 (rx 9) (rx 31) _ r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run140 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 140)
    (e31 : m.regs.get? .x31 = some x)
    (ok : readable g (x+177) 8) (align : (x+177).toNat % 8 = 0) :
    Chain g m [rd g.key 140 (x+177)]
      (assign g m 144 .x7 (g.word m (x+177))) := by
  let q := phase g m 144
  have fq : Frame g q := f.set _ _ (by decide)
  have s31 : q.regs.get? .x31 = some x := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  refine .next pc (by decide) (by decide) (by simp [accessAt,e31,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 50 (by decide) rfl (by decide) (by decide) 144 rfl (spot g 144) (t := put q .x7 (g.word m (x+177)))
  · exact loadAt h fq 177 (rx 31) (rx 7) r31 ok align rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run144 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 144)
    (e7 : m.regs.get? .x7 = some x)
    (e5 : m.regs.get? .x5 = some y) :
    Chain g m [bare g.key 144]
      (assign g m 148 .x28 (x-y)) := by
  let q := phase g m 148
  have s7 : q.regs.get? .x7 = some x := (read_put_other _ _ _ _ (by decide)).trans e7
  have r7 := x7 s7
  have s5 : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans e5
  have r5 := x5 s5
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 51 (by decide) rfl (by decide) (by decide) 148 rfl (spot g 148) (t := put q .x28 (x-y))
  · exact aluSub (rx 7) (rx 5) (rx 28) r7 r5 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run152 (h : Grants g) (f : Frame g m) (pc : At g m 152) :
    Chain g m [bare g.key 152]
      (assign g m 154 .x28 0) := by
  let q := phase g m 154
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 53 (by decide) rfl (by decide) (by decide) 154 rfl (spot g 154) (t := put q .x28 0)
  · exact add_immediate 0 (rx 0) (rx 28) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run154 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 154)
    (e9 : m.regs.get? .x9 = some x) :
    Chain g m [bare g.key 154]
      (assign g m 158 .x31 (x + 2047)) := by
  let q := phase g m 158
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 54 (by decide) rfl (by decide) (by decide) 158 rfl (spot g 158) (t := put q .x31 (x + 2047))
  · exact add_immediate 2047 (rx 9) (rx 31) _ r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run158 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 158)
    (e31 : m.regs.get? .x31 = some x)
    (e28 : m.regs.get? .x28 = some y)
    (ok : writer g (x+177)) (align : (x+177).toNat % 8 = 0) :
    Chain g m [wr g.key 158 (x+177)]
      (put (patchWord (phase g m 162) (g.phys (x+177)) y) .PC (spot g 162)) := by
  let q := phase g m 162
  have fq : Frame g q := f.set _ _ (by decide)
  have s31 : q.regs.get? .x31 = some x := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  have s28 : q.regs.get? .x28 = some y := (read_put_other _ _ _ _ (by decide)).trans e28
  have r28 := x28 s28
  refine .next pc (by decide) (by decide) (by simp [accessAt,e31,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 55 (by decide) rfl (by decide) (by decide) 162 rfl (spot g 162) (t := patchWord q (g.phys (x+177)) y)
  · exact run_store_word (rx 28) 177 (h.word q fq (x+177) ok) align (rx 31) r31 rfl r28
  · rw [wordRegs]; exact read_put _ _ _

end Quic.DropSpaceRecords.RISCV64
