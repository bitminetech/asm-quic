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

theorem run164 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 164)
    (e18 : m.regs.get? .x18 = some x) :
    Chain g m [bare g.key 164]
      (assign g m 166 .x11 x) := by
  let q := phase g m 166
  have s18 : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans e18
  have r18 := x18 s18
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 57 (by decide) rfl (by decide) (by decide) 166 rfl (spot g 166) (t := put q .x11 x)
  · exact move_into (rx 18) (rx 11) x r18 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run166 {y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 166)
    (e2 : m.regs.get? .x2 = some g.fp)
    (e11 : m.regs.get? .x11 = some y) :
    Chain g m [wr g.key 166 (slot g 112)]
      (put (patchWord (phase g m 168) (g.phys (slot g 112)) y) .PC (spot g 168)) := by
  let q := phase g m 168
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  have s11 : q.regs.get? .x11 = some y := (read_put_other _ _ _ _ (by decide)).trans e11
  have r11 := x11 s11
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 58 (by decide) rfl (by decide) (by decide) 168 rfl (spot g 168) (t := patchWord q (g.phys (slot g 112)) y)
  · exact run_store_word (rx 11) 112 (h.word q fq (slot g 112) (.inl ⟨14,by decide,rfl⟩)) (h.align (i := 14) (by decide)) (rx 2) r2 rfl r11
  · rw [wordRegs]; exact read_put _ _ _

theorem run168 (h : Grants g) (f : Frame g m) (pc : At g m 168)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [bare g.key 168]
      (assign g m 170 .x10 (g.fp + 112)) := by
  let q := phase g m 170
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 59 (by decide) rfl (by decide) (by decide) 170 rfl (spot g 170) (t := put q .x10 (g.fp + 112))
  · exact add_immediate 112 (rx 2) (rx 10) _ r2 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run170 (h : Grants g) (f : Frame g m) (pc : At g m 170)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [bare g.key 170]
      (assign g m 172 .x11 (g.fp + 120)) := by
  let q := phase g m 172
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  have r2 := x2 s2
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 60 (by decide) rfl (by decide) (by decide) 172 rfl (spot g 172) (t := put q .x11 (g.fp + 120))
  · exact add_immediate 120 (rx 2) (rx 11) _ r2 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run172 (h : Grants g) (f : Frame g m) (pc : At g m 172)
    (aligned : Sail.BitVec.access (g.base-2544) 0 = 0#1) :
    Chain g m [bare g.key 172]
      (put (put (put (phase g m 176) .nextPC (g.base-2544)) .x1 (spot g 176)) .PC (g.base-2544)) := by
  let q := phase g m 176
  have fq : Frame g q := f.set _ _ (by decide)
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 61 (by decide) rfl (by decide) (by decide) 176 rfl (g.base-2544) (t := put (put q .nextPC (g.base-2544)) .x1 (spot g 176))
  · have link : spot g 172 + ((-2716 : BitVec 21).signExtend 64) = (g.base-2544) := by
      change g.base + 172#64 + (-2716#64) = _
      bv_omega
    have even := aligned
    rw [← link] at even
    have e := jump_link (-2716) (spot g 172) (spot g 176) (s := q)
      ((read_put_other _ _ _ _ (by decide)).trans pc) (read_put _ _ _) even (h.zca q fq)
    rw [link] at e
    exact e
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run176 (h : Grants g) (f : Frame g m) (pc : At g m 176)
    (e2 : m.regs.get? .x2 = some g.fp) :
    Chain g m [rd g.key 176 (slot g 120)]
      (assign g m 178 .x10 (g.word m (slot g 120))) := by
  let q := phase g m 178
  have fq : Frame g q := f.set _ _ (by decide)
  have s2 : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans e2
  refine .next pc (by decide) (by decide) (by simp [accessAt,e2,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 62 (by decide) rfl (by decide) (by decide) 178 rfl (spot g 178) (t := put q .x10 (g.word m (slot g 120)))
  · exact loadStack h fq s2 15 (by decide) 120 rfl (rx 10) rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run178 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 178)
    (e10 : m.regs.get? .x10 = some x)
    (e9 : m.regs.get? .x9 = some y) :
    Chain g m [bare g.key 178]
      (assign g m 180 .x10 (x+y)) := by
  let q := phase g m 180
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  have s9 : q.regs.get? .x9 = some y := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 63 (by decide) rfl (by decide) (by decide) 180 rfl (spot g 180) (t := put q .x10 (x+y))
  · exact aluAdd (rx 10) (rx 9) (rx 10) r10 r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run180 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 180)
    (e10 : m.regs.get? .x10 = some x)
    (ok : writer g (x+488)) (align : (x+488).toNat % 8 = 0) :
    Chain g m [wr g.key 180 (x+488)]
      (put (patchWord (phase g m 184) (g.phys (x+488)) 0) .PC (spot g 184)) := by
  let q := phase g m 184
  have fq : Frame g q := f.set _ _ (by decide)
  have s10 : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans e10
  have r10 := x10 s10
  refine .next pc (by decide) (by decide) (by simp [accessAt,e10,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 64 (by decide) rfl (by decide) (by decide) 184 rfl (spot g 184) (t := patchWord q (g.phys (x+488)) 0)
  · exact run_store_word (rx 0) 488 (h.word q fq (x+488) ok) align (rx 10) r10 rfl rfl
  · rw [wordRegs]; exact read_put _ _ _

theorem run184 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 184)
    (e9 : m.regs.get? .x9 = some x) :
    Chain g m [bare g.key 184]
      (assign g m 188 .x31 (x + 2047)) := by
  let q := phase g m 188
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 65 (by decide) rfl (by decide) (by decide) 188 rfl (spot g 188) (t := put q .x31 (x + 2047))
  · exact add_immediate 2047 (rx 9) (rx 31) _ r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run188 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 188)
    (e31 : m.regs.get? .x31 = some x)
    (ok : readable g (x+169) 8) (align : (x+169).toNat % 8 = 0) :
    Chain g m [rd g.key 188 (x+169)]
      (assign g m 192 .x5 (g.word m (x+169))) := by
  let q := phase g m 192
  have fq : Frame g q := f.set _ _ (by decide)
  have s31 : q.regs.get? .x31 = some x := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  refine .next pc (by decide) (by decide) (by simp [accessAt,e31,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 66 (by decide) rfl (by decide) (by decide) 192 rfl (spot g 192) (t := put q .x5 (g.word m (x+169)))
  · exact loadAt h fq 169 (rx 31) (rx 5) r31 ok align rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run196 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 196)
    (e9 : m.regs.get? .x9 = some x) :
    Chain g m [bare g.key 196]
      (assign g m 200 .x31 (x + 2047)) := by
  let q := phase g m 200
  have s9 : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans e9
  have r9 := x9 s9
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 68 (by decide) rfl (by decide) (by decide) 200 rfl (spot g 200) (t := put q .x31 (x + 2047))
  · exact add_immediate 2047 (rx 9) (rx 31) _ r9 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run200 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 200)
    (e31 : m.regs.get? .x31 = some x)
    (ok : readable g (x+145) 8) (align : (x+145).toNat % 8 = 0) :
    Chain g m [rd g.key 200 (x+145)]
      (assign g m 204 .x11 (g.word m (x+145))) := by
  let q := phase g m 204
  have fq : Frame g q := f.set _ _ (by decide)
  have s31 : q.regs.get? .x31 = some x := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  refine .next pc (by decide) (by decide) (by simp [accessAt,e31,slot,relativeAddress]) ?_ (.done _)
  apply ret h f pc 69 (by decide) rfl (by decide) (by decide) 204 rfl (spot g 204) (t := put q .x11 (g.word m (x+145)))
  · exact loadAt h fq 145 (rx 31) (rx 11) r31 ok align rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run204 {x : Address} (h : Grants g) (f : Frame g m) (pc : At g m 204)
    (e31 : m.regs.get? .x31 = some x) :
    Chain g m [bare g.key 204]
      (assign g m 208 .x10 (x + 153)) := by
  let q := phase g m 208
  have s31 : q.regs.get? .x31 = some x := (read_put_other _ _ _ _ (by decide)).trans e31
  have r31 := x31 s31
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 70 (by decide) rfl (by decide) (by decide) 208 rfl (spot g 208) (t := put q .x10 (x + 153))
  · exact add_immediate 153 (rx 31) (rx 10) _ r31 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run208 {x y : Address} (h : Grants g) (f : Frame g m) (pc : At g m 208)
    (e11 : m.regs.get? .x11 = some x)
    (e25 : m.regs.get? .x25 = some y) :
    Chain g m [bare g.key 208]
      (assign g m 210 .x11 (x+y)) := by
  let q := phase g m 210
  have s11 : q.regs.get? .x11 = some x := (read_put_other _ _ _ _ (by decide)).trans e11
  have r11 := x11 s11
  have s25 : q.regs.get? .x25 = some y := (read_put_other _ _ _ _ (by decide)).trans e25
  have r25 := x25 s25
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 71 (by decide) rfl (by decide) (by decide) 210 rfl (spot g 210) (t := put q .x11 (x+y))
  · exact aluAdd (rx 11) (rx 25) (rx 11) r11 r25 rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run210 (h : Grants g) (f : Frame g m) (pc : At g m 210)
    (aligned : Sail.BitVec.access (g.base-48) 0 = 0#1) :
    Chain g m [bare g.key 210]
      (put (put (put (phase g m 214) .nextPC (g.base-48)) .x1 (spot g 214)) .PC (g.base-48)) := by
  let q := phase g m 214
  have fq : Frame g q := f.set _ _ (by decide)
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 72 (by decide) rfl (by decide) (by decide) 214 rfl (g.base-48) (t := put (put q .nextPC (g.base-48)) .x1 (spot g 214))
  · have link : spot g 210 + ((-258 : BitVec 21).signExtend 64) = (g.base-48) := by
      change g.base + 210#64 + (-258#64) = _
      bv_omega
    have even := aligned
    rw [← link] at even
    have e := jump_link (-258) (spot g 210) (spot g 214) (s := q)
      ((read_put_other _ _ _ _ (by decide)).trans pc) (read_put _ _ _) even (h.zca q fq)
    rw [link] at e
    exact e
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem run214 (h : Grants g) (f : Frame g m) (pc : At g m 214) :
    Chain g m [bare g.key 214]
      (assign g m 216 .x10 0) := by
  let q := phase g m 216
  refine .next pc (by decide) (by decide) (rfl) ?_ (.done _)
  apply ret h f pc 73 (by decide) rfl (by decide) (by decide) 216 rfl (spot g 216) (t := put q .x10 0)
  · exact add_immediate 0 (rx 0) (rx 10) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.DropSpaceRecords.RISCV64
