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

theorem run118 (h : Grants g) (f : Frame g m) (pc : At g m 118)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [rd g.key 118 (slot g 128)]
      (assign g m 120 .x12 (g.word m (slot g 128))) := by
  let q := phase g m 120
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 45 (by decide) rfl (by decide) (by decide) 120 rfl (spot g 120) (t := put q .x12 (g.word m (slot g 128)))
  · exact loadStack h fq s2 16 (by decide) 128 rfl (rx 12) rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run120 (h : Grants g) (f : Frame g m) (pc : At g m 120)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [rd g.key 120 (slot g 136)]
      (assign g m 122 .x11 (g.word m (slot g 136))) := by
  let q := phase g m 122
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 46 (by decide) rfl (by decide) (by decide) 122 rfl (spot g 122) (t := put q .x11 (g.word m (slot g 136)))
  · exact loadStack h fq s2 17 (by decide) 136 rfl (rx 11) rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run122 (h : Grants g) (f : Frame g m) (pc : At g m 122)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [rd g.key 122 (slot g 144)]
      (assign g m 124 .x10 (g.word m (slot g 144))) := by
  let q := phase g m 124
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 47 (by decide) rfl (by decide) (by decide) 124 rfl (spot g 124) (t := put q .x10 (g.word m (slot g 144)))
  · exact loadStack h fq s2 18 (by decide) 144 rfl (rx 10) rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run124 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 124)
    (e10 : m.regs.get? .x10 = some x)
    (e12 : m.regs.get? .x12 = some y) :
    Chain g m [bare g.key 124]
      (assign g m 126 .x10 (x+y)) := by
  let q := phase g m 126
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  have s12 : q.regs.get? .x12 = some y := (read_put_other _ _ _ _ (by decide)).trans e12
  have r12 := x12 s12
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 48 (by decide) rfl (by decide) (by decide) 126 rfl (spot g 126) (t := put q .x10 (x+y))
  · exact aluAdd (rx 10) (rx 12) (rx 10) r10 r12 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run128 (h : Grants g) (f : Frame g m) (pc : At g m 128) :
    Chain g m [bare g.key 128]
      (assign g m 130 .x10 0) := by
  let q := phase g m 130
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 50 (by decide) rfl (by decide) (by decide) 130 rfl (spot g 130) (t := put q .x10 0)
  · exact add_immediate 0 (rx 0) (rx 10) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run130 (h : Grants g) (f : Frame g m) (pc : At g m 130) :
    Chain g m [bare g.key 130]
      (assign g m 132 .x11 0) := by
  let q := phase g m 132
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 51 (by decide) rfl (by decide) (by decide) 132 rfl (spot g 132) (t := put q .x11 0)
  · exact add_immediate 0 (rx 0) (rx 11) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run134 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 134)
    (e10 : m.regs.get? .x10 = some x)
    (e9 : m.regs.get? .x9 = some y) :
    Chain g m [bare g.key 134]
      (assign g m 138 .x5 (x-y)) := by
  let q := phase g m 138
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  have s9 : q.regs.get? .x9 = some y := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 53 (by decide) rfl (by decide) (by decide) 138 rfl (spot g 138) (t := put q .x5 (x-y))
  · exact aluSub (rx 10) (rx 9) (rx 5) r10 r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run138 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 138)
    (e20 : m.regs.get? .x20 = some x)
    (e19 : m.regs.get? .x19 = some g.out) :
    Chain g m [wr g.key 138 (outAt g 0)]
      (put (patchWord (phase g m 142) (g.phys (outAt g 0)) x) .PC (spot g 142)) := by
  let q := phase g m 142
  have fq : Frame g q := f.set _ _ (by decide)
  have s20 : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans e20
  have r20 := x20 s20
  have s19 : q.regs.get? .x19 = some g.out := (read_put_other _ _ _ _ (by decide)).trans e19
  have r19 := x19 s19
  refine .next pc (by decide) (by decide) (by simp [accessAt,e19,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 54 (by decide) rfl (by decide) (by decide) 142 rfl (spot g 142) (t := patchWord q (g.phys (outAt g 0)) x)
  · have grant := h.word q fq (outAt g 0) (.inr ⟨0,by decide,rfl⟩)
    have align : (outAt g 0).toNat % 8 = 0 := by
      unfold outAt
      rw [offNat _ _ (by have := h.outBound; omega)]
      have bound : g.out.toNat % 8 = 0 := h.owned.aligned
      omega
    exact run_store_word (rx 20) 0 grant align (rx 19) r19 rfl r20
  · rw [wordRegs]; exact read_put _ _ _

theorem run142 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 142)
    (e11 : m.regs.get? .x11 = some x)
    (e19 : m.regs.get? .x19 = some g.out) :
    Chain g m [wr g.key 142 (outAt g 8)]
      (put (patchWord (phase g m 146) (g.phys (outAt g 8)) x) .PC (spot g 146)) := by
  let q := phase g m 146
  have fq : Frame g q := f.set _ _ (by decide)
  have s11 : q.regs.get? .x11 = some x := (read_put_other _ _ _ _ (by decide)).trans e11
  have r11 := x11 s11
  have s19 : q.regs.get? .x19 = some g.out := (read_put_other _ _ _ _ (by decide)).trans e19
  have r19 := x19 s19
  refine .next pc (by decide) (by decide) (by simp [accessAt,e19,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 55 (by decide) rfl (by decide) (by decide) 146 rfl (spot g 146) (t := patchWord q (g.phys (outAt g 8)) x)
  · have grant := h.word q fq (outAt g 8) (.inr ⟨1,by decide,rfl⟩)
    have align : (outAt g 8).toNat % 8 = 0 := by
      unfold outAt
      rw [offNat _ _ (by have := h.outBound; omega)]
      have bound : g.out.toNat % 8 = 0 := h.owned.aligned
      omega
    exact run_store_word (rx 11) 8 grant align (rx 19) r19 rfl r11
  · rw [wordRegs]; exact read_put _ _ _

theorem run146 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 146)
    (e5 : m.regs.get? .x5 = some x)
    (e19 : m.regs.get? .x19 = some g.out) :
    Chain g m [wr g.key 146 (outAt g 16)]
      (put (patchWord (phase g m 150) (g.phys (outAt g 16)) x) .PC (spot g 150)) := by
  let q := phase g m 150
  have fq : Frame g q := f.set _ _ (by decide)
  have s5 : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans e5
  have r5 := x5 s5
  have s19 : q.regs.get? .x19 = some g.out := (read_put_other _ _ _ _ (by decide)).trans e19
  have r19 := x19 s19
  refine .next pc (by decide) (by decide) (by simp [accessAt,e19,slot,outAt,relativeAddress]) ?_ (.done _)
  apply ret h f pc 56 (by decide) rfl (by decide) (by decide) 150 rfl (spot g 150) (t := patchWord q (g.phys (outAt g 16)) x)
  · have grant := h.word q fq (outAt g 16) (.inr ⟨2,by decide,rfl⟩)
    have align : (outAt g 16).toNat % 8 = 0 := by
      unfold outAt
      rw [offNat _ _ (by have := h.outBound; omega)]
      have bound : g.out.toNat % 8 = 0 := h.owned.aligned
      omega
    exact run_store_word (rx 5) 16 grant align (rx 19) r19 rfl r5
  · rw [wordRegs]; exact read_put _ _ _

theorem run150 (h : Grants g) (f : Frame g m) (pc : At g m 150) :
    Chain g m [bare g.key 150]
      (assign g m 152 .x10 0) := by
  let q := phase g m 152
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 57 (by decide) rfl (by decide) (by decide) 152 rfl (spot g 152) (t := put q .x10 0)
  · exact add_immediate 0 (rx 0) (rx 10) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run154 (h : Grants g) (f : Frame g m) (pc : At g m 154) :
    Chain g m [bare g.key 154]
      (assign g m 156 .x10 2) := by
  let q := phase g m 156
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 59 (by decide) rfl (by decide) (by decide) 156 rfl (spot g 156) (t := put q .x10 2)
  · exact add_immediate 2 (rx 0) (rx 10) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.V2.RISCV64
