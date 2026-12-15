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

theorem run28 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 28)
    (e10 : m.regs.get? .x10 = some x) :
    Chain g m [bare g.key 28]
      (assign g m 30 .x25 x) := by
  let q := phase g m 30
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 14 (by decide) rfl (by decide) (by decide) 30 rfl (spot g 30) (t := put q .x25 x)
  · exact move_into (rx 10) (rx 25) x r10 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run30 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 30)
    (e11 : m.regs.get? .x11 = some x)
    (ok : readable g (x+0) 8) (align : (x+0).toNat % 8 = 0) :
    Chain g m [rd g.key 30 (x+0)]
      (assign g m 32 .x9 (g.word m (x+0))) := by
  let q := phase g m 32
  have fq : Frame g q := f.set _ _ (by decide)
  have s11 : q.regs.get? .x11 = some x := (read_put_other _ _ _ _ (by decide)).trans e11
  have r11 := x11 s11
  refine .next pc (by decide) (by decide) (by simp [accessAt,e11,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 15 (by decide) rfl (by decide) (by decide) 32 rfl (spot g 32) (t := put q .x9 (g.word m (x+0)))
  · exact loadAt h fq 0 (rx 11) (rx 9) r11 ok align rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run32 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 32)
    (e9 : m.regs.get? .x9 = some x)
    (e25 : m.regs.get? .x25 = some y) :
    Chain g m [bare g.key 32]
      (assign g m 34 .x9 (x+y)) := by
  let q := phase g m 34
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  have s25 : q.regs.get? .x25 = some y := (read_put_other _ _ _ _ (by decide)).trans e25
  have r25 := x25 s25
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 16 (by decide) rfl (by decide) (by decide) 34 rfl (spot g 34) (t := put q .x9 (x+y))
  · exact aluAdd (rx 9) (rx 25) (rx 9) r9 r25 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run34 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 34)
    (e11 : m.regs.get? .x11 = some x)
    (ok : readable g (x+8) 8) (align : (x+8).toNat % 8 = 0) :
    Chain g m [rd g.key 34 (x+8)]
      (assign g m 38 .x18 (g.word m (x+8))) := by
  let q := phase g m 38
  have fq : Frame g q := f.set _ _ (by decide)
  have s11 : q.regs.get? .x11 = some x := (read_put_other _ _ _ _ (by decide)).trans e11
  have r11 := x11 s11
  refine .next pc (by decide) (by decide) (by simp [accessAt,e11,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 17 (by decide) rfl (by decide) (by decide) 38 rfl (spot g 38) (t := put q .x18 (g.word m (x+8)))
  · exact loadAt h fq 8 (rx 11) (rx 18) r11 ok align rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run38 (h : Grants g) (f : Frame g m) (pc : At g m 38) :
    Chain g m [bare g.key 38]
      (assign g m 40 .x19 0) := by
  let q := phase g m 40
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 18 (by decide) rfl (by decide) (by decide) 40 rfl (spot g 40) (t := put q .x19 0)
  · exact add_immediate 0 (rx 0) (rx 19) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run40 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 40)
    (e9 : m.regs.get? .x9 = some x) :
    Chain g m [bare g.key 40]
      (assign g m 44 .x31 (x + 2047)) := by
  let q := phase g m 44
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 19 (by decide) rfl (by decide) (by decide) 44 rfl (spot g 44) (t := put q .x31 (x + 2047))
  · exact add_immediate 2047 (rx 9) (rx 31) _ r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run44 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 44)
    (e31 : m.regs.get? .x31 = some x)
    (ok : readable g (x+169) 8) (align : (x+169).toNat % 8 = 0) :
    Chain g m [rd g.key 44 (x+169)]
      (assign g m 48 .x5 (g.word m (x+169))) := by
  let q := phase g m 48
  have fq : Frame g q := f.set _ _ (by decide)
  have s31 : q.regs.get? .x31 = some x := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  refine .next pc (by decide) (by decide) (by simp [accessAt,e31,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 20 (by decide) rfl (by decide) (by decide) 48 rfl (spot g 48) (t := put q .x5 (g.word m (x+169)))
  · exact loadAt h fq 169 (rx 31) (rx 5) r31 ok align rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run52 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 52)
    (e19 : m.regs.get? .x19 = some x) :
    Chain g m [bare g.key 52]
      (assign g m 54 .x10 x) := by
  let q := phase g m 54
  have s19 : q.regs.get? .x19 = some x := (read_put_other _ _ _ _ (by decide)).trans e19
  have r19 := x19 s19
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 22 (by decide) rfl (by decide) (by decide) 54 rfl (spot g 54) (t := put q .x10 x)
  · exact move_into (rx 19) (rx 10) x r19 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run54 {y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 54)
    (e2 : m.regs.get? .x2 = some g.fp)
    (e10 : m.regs.get? .x10 = some y) :
    Chain g m [wr g.key 54 (slot g 112)]
      (put (patchWord (phase g m 56) (g.phys (slot g 112)) y) .PC (spot g 56)) := by
  let q := phase g m 56
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  have s10 : q.regs.get? .x10 = some y := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 23 (by decide) rfl (by decide) (by decide) 56 rfl (spot g 56) (t := patchWord q (g.phys (slot g 112)) y)
  · exact run_store_word (rx 10) 112 (h.word q fq (slot g 112) (.inl ⟨14,by decide,rfl⟩)) (h.align (i := 14) (by decide)) (rx 2) r2 rfl r10
  · rw [wordRegs]; exact read_put _ _ _

theorem run56 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 56)
    (e9 : m.regs.get? .x9 = some x) :
    Chain g m [bare g.key 56]
      (assign g m 58 .x10 x) := by
  let q := phase g m 58
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 24 (by decide) rfl (by decide) (by decide) 58 rfl (spot g 58) (t := put q .x10 x)
  · exact move_into (rx 9) (rx 10) x r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run58 (h : Grants g) (f : Frame g m) (pc : At g m 58)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [bare g.key 58]
      (assign g m 60 .x11 (g.fp + 112)) := by
  let q := phase g m 60
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 25 (by decide) rfl (by decide) (by decide) 60 rfl (spot g 60) (t := put q .x11 (g.fp + 112))
  · exact add_immediate 112 (rx 2) (rx 11) _ r2 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run60 (h : Grants g) (f : Frame g m) (pc : At g m 60)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [bare g.key 60]
      (assign g m 62 .x12 (g.fp + 120)) := by
  let q := phase g m 62
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 26 (by decide) rfl (by decide) (by decide) 62 rfl (spot g 62) (t := put q .x12 (g.fp + 120))
  · exact add_immediate 120 (rx 2) (rx 12) _ r2 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run62 (h : Grants g) (f : Frame g m) (pc : At g m 62)
    (aligned : Sail.BitVec.access (g.base-672) 0 = 0#1) :
    Chain g m [bare g.key 62]
      (put (put (put (phase g m 66) .nextPC (g.base-672)) .x1 (spot g 66)) .PC (g.base-672)) := by
  let q := phase g m 66
  have fq : Frame g q := f.set _ _ (by decide)
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 27 (by decide) rfl (by decide) (by decide) 66 rfl (g.base-672) (t := put (put q .nextPC (g.base-672)) .x1 (spot g 66))
  · have link : spot g 62 + ((-734 : BitVec 21).signExtend 64) = (g.base-672) := by
      change g.base + 62#64 + (-734#64) = _
      bv_omega
    have even := aligned
    rw [← link] at even
    have e := jump_link (-734) (spot g 62) (spot g 66) (s := q)
      ((read_put_other _ _ _ _ (by decide)).trans pc) (read_put _ _ _) even (h.zca q fq)
    rw [link] at e
    exact e
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.DropSpaceRecords.RISCV64
