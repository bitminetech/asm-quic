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

theorem run46 (h : Grants g) (f : Frame g m) (pc : At g m 46)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [rd g.key 46 (slot g 128)]
      (assign g m 48 .x5 (g.word m (slot g 128))) := by
  let q := phase g m 48
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 21 (by decide) rfl (by decide) (by decide) 48 rfl (spot g 48) (t := put q .x5 (g.word m (slot g 128)))
  · exact loadStack h fq s2 16 (by decide) 128 rfl (rx 5) rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run48 (h : Grants g) (f : Frame g m) (pc : At g m 48)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [rd g.key 48 (slot g 136)]
      (assign g m 50 .x20 (g.word m (slot g 136))) := by
  let q := phase g m 50
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 22 (by decide) rfl (by decide) (by decide) 50 rfl (spot g 50) (t := put q .x20 (g.word m (slot g 136)))
  · exact loadStack h fq s2 17 (by decide) 136 rfl (rx 20) rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run50 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 50)
    (e9 : m.regs.get? .x9 = some x)
    (e5 : m.regs.get? .x5 = some y) :
    Chain g m [bare g.key 50]
      (assign g m 54 .x10 (x+y)) := by
  let q := phase g m 54
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  have s5 : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans e5
  have r5 := x5 s5
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 23 (by decide) rfl (by decide) (by decide) 54 rfl (spot g 54) (t := put q .x10 (x+y))
  · exact aluAdd (rx 9) (rx 5) (rx 10) r9 r5 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run54 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 54)
    (e18 : m.regs.get? .x18 = some x) :
    Chain g m [bare g.key 54]
      (assign g m 56 .x11 x) := by
  let q := phase g m 56
  have s18 : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans e18
  have r18 := x18 s18
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 24 (by decide) rfl (by decide) (by decide) 56 rfl (spot g 56) (t := put q .x11 x)
  · exact move_into (rx 18) (rx 11) x r18 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run60 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 60)
    (e10 : m.regs.get? .x10 = some x)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [wr g.key 60 (slot g 144)]
      (put (patchWord (phase g m 62) (g.phys (slot g 144)) x) .PC (spot g 62)) := by
  let q := phase g m 62
  have fq : Frame g q := f.set _ _ (by decide)
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 26 (by decide) rfl (by decide) (by decide) 62 rfl (spot g 62) (t := patchWord q (g.phys (slot g 144)) x)
  · have grant := h.word q fq (slot g 144) (.inl ⟨18,by decide,rfl⟩)
    exact run_store_word (rx 10) 144 grant (h.align (i := 18) (by decide)) (rx 2) r2 rfl r10
  · rw [wordRegs]; exact read_put _ _ _

theorem run62 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 62)
    (e11 : m.regs.get? .x11 = some x)
    (e10 : m.regs.get? .x10 = some y) :
    Chain g m [bare g.key 62]
      (assign g m 66 .x13 (x-y)) := by
  let q := phase g m 66
  have s11 : q.regs.get? .x11 = some x := (read_put_other _ _ _ _ (by decide)).trans e11
  have r11 := x11 s11
  have s10 : q.regs.get? .x10 = some y := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 27 (by decide) rfl (by decide) (by decide) 66 rfl (spot g 66) (t := put q .x13 (x-y))
  · exact aluSub (rx 11) (rx 10) (rx 13) r11 r10 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run66 (h : Grants g) (f : Frame g m) (pc : At g m 66) :
    Chain g m [bare g.key 66]
      (assign g m 68 .x14 8) := by
  let q := phase g m 68
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 28 (by decide) rfl (by decide) (by decide) 68 rfl (spot g 68) (t := put q .x14 8)
  · exact add_immediate 8 (rx 0) (rx 14) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run72 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 72)
    (e14 : m.regs.get? .x14 = some x) :
    Chain g m [bare g.key 72]
      (assign g m 74 .x13 x) := by
  let q := phase g m 74
  have s14 : q.regs.get? .x14 = some x := (read_put_other _ _ _ _ (by decide)).trans e14
  have r14 := x14 s14
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 30 (by decide) rfl (by decide) (by decide) 74 rfl (spot g 74) (t := put q .x13 x)
  · exact move_into (rx 14) (rx 13) x r14 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run74 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 74)
    (e13 : m.regs.get? .x13 = some x)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [wr g.key 74 (slot g 120)]
      (put (patchWord (phase g m 76) (g.phys (slot g 120)) x) .PC (spot g 76)) := by
  let q := phase g m 76
  have fq : Frame g q := f.set _ _ (by decide)
  have s13 : q.regs.get? .x13 = some x := (read_put_other _ _ _ _ (by decide)).trans e13
  have r13 := x13 s13
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 31 (by decide) rfl (by decide) (by decide) 76 rfl (spot g 76) (t := patchWord q (g.phys (slot g 120)) x)
  · have grant := h.word q fq (slot g 120) (.inl ⟨15,by decide,rfl⟩)
    exact run_store_word (rx 13) 120 grant (h.align (i := 15) (by decide)) (rx 2) r2 rfl r13
  · rw [wordRegs]; exact read_put _ _ _

theorem run76 (h : Grants g) (f : Frame g m) (pc : At g m 76)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [bare g.key 76]
      (assign g m 78 .x14 (g.fp + 112)) := by
  let q := phase g m 78
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 32 (by decide) rfl (by decide) (by decide) 78 rfl (spot g 78) (t := put q .x14 (g.fp + 112))
  · exact add_immediate 112 (rx 2) (rx 14) _ r2 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run78 (h : Grants g) (f : Frame g m) (pc : At g m 78) :
    Chain g m [bare g.key 78]
      (assign g m 80 .x15 0) := by
  let q := phase g m 80
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 33 (by decide) rfl (by decide) (by decide) 80 rfl (spot g 80) (t := put q .x15 0)
  · exact add_immediate 0 (rx 0) (rx 15) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.V2.RISCV64
