import Proofs.QuicExpandLabelRISCV64Decode
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.ExpandLabel.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

private abbrev r : BitVec 5 → regidx := .Regidx

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem site292 : Certified 292 4 (.STORE (0, r 15, r 10, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 292 = encdec_backwards 0x00f50023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site296 : Certified 296 2 (.ITYPE (1, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 296 = encdec_compressed_backwards 0x0505 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site298 : Certified 298 2 (.ITYPE (1, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 298 = encdec_compressed_backwards 0x0585 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site300 : Certified 300 2 (.ITYPE (-1, r 12, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 300 = encdec_compressed_backwards 0x167d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site302 : Certified 302 2 (.JAL (-16, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 302 = encdec_compressed_backwards 0xbfc5 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site304 : Certified 304 4 (.STORE (0, r 21, r 10, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 304 = encdec_backwards 0x01550023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site308 : Certified 308 2 (.ITYPE (1, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 308 = encdec_compressed_backwards 0x0505 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site310 : Certified 310 2 (.RTYPE (r 20, r 0, r 11, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 310 = encdec_compressed_backwards 0x85d2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site312 : Certified 312 2 (.RTYPE (r 21, r 0, r 12, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 312 = encdec_compressed_backwards 0x8656 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site314 : Certified 314 4 (.STORE (576, r 12, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 314 = encdec_backwards 0x24c13023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site318 : Certified 318 2 (.RTYPE (r 10, r 12, r 12, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 318 = encdec_compressed_backwards 0x962a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site320 : Certified 320 4 (.STORE (584, r 12, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 320 = encdec_backwards 0x24c13423 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site324 : Certified 324 4 (.RTYPE (r 11, r 10, r 12, .OR)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 324 = encdec_backwards 0x00b56633 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site328 : Certified 328 2 (.ITYPE (7, r 12, r 12, .ANDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 328 = encdec_compressed_backwards 0x8a1d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site330 : Certified 330 2 (.BTYPE (14, r 0, r 12, .BNE)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 330 = encdec_compressed_backwards 0xe619 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site332 : Certified 332 2 (.ITYPE (576, r 2, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 332 = encdec_compressed_backwards 0x0490 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site334 : Certified 334 4 (.JAL (-2494, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 334 = encdec_backwards 0xe42ff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site338 : Certified 338 4 (.LOAD (584, r 2, r 10, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 338 = encdec_backwards 0x24813503 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site342 : Certified 342 2 (.JAL (50, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 342 = encdec_compressed_backwards 0xa80d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site344 : Certified 344 4 (.LOAD (576, r 2, r 12, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 344 = encdec_backwards 0x24013603 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site348 : Certified 348 4 (.RTYPE (r 11, r 10, r 13, .OR)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 348 = encdec_backwards 0x00b566b3 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site352 : Certified 352 2 (.ITYPE (7, r 13, r 13, .ANDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 352 = encdec_compressed_backwards 0x8a9d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site354 : Certified 354 2 (.BTYPE (20, r 0, r 13, .BNE)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 354 = encdec_compressed_backwards 0xea91 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site356 : Certified 356 2 (.ITYPE (8, r 0, r 14, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 356 = encdec_compressed_backwards 0x4721 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site358 : Certified 358 4 (.BTYPE (16, r 14, r 12, .BLTU)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 358 = encdec_backwards 0x00e66863 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site362 : Certified 362 2 (.LOAD (0, r 11, r 15, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 362 = encdec_compressed_backwards 0x619c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site364 : Certified 364 2 (.STORE (0, r 15, r 10, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 364 = encdec_compressed_backwards 0xe11c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site366 : Certified 366 2 (.ITYPE (8, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 366 = encdec_compressed_backwards 0x0521 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site368 : Certified 368 2 (.ITYPE (8, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 368 = encdec_compressed_backwards 0x05a1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site370 : Certified 370 2 (.ITYPE (-8, r 12, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 370 = encdec_compressed_backwards 0x1661 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site372 : Certified 372 2 (.JAL (-14, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 372 = encdec_compressed_backwards 0xbfcd from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site374 : Certified 374 2 (.BTYPE (18, r 0, r 12, .BEQ)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 374 = encdec_compressed_backwards 0xca09 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site376 : Certified 376 4 (.LOAD (0, r 11, r 15, true, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 376 = encdec_backwards 0x0005c783 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site380 : Certified 380 4 (.STORE (0, r 15, r 10, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 380 = encdec_backwards 0x00f50023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site384 : Certified 384 2 (.ITYPE (1, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 384 = encdec_compressed_backwards 0x0505 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site386 : Certified 386 2 (.ITYPE (1, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 386 = encdec_compressed_backwards 0x0585 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site388 : Certified 388 2 (.ITYPE (-1, r 12, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 388 = encdec_compressed_backwards 0x167d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site390 : Certified 390 2 (.JAL (-16, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 390 = encdec_compressed_backwards 0xbfc5 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site392 : Certified 392 4 (.RTYPE (r 24, r 10, r 5, .SUB)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 392 = encdec_backwards 0x418502b3 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site396 : Certified 396 2 (.STORE (184, r 5, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 396 = encdec_compressed_backwards 0xfd16 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site398 : Certified 398 4 (.ITYPE (104, r 0, r 31, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 398 = encdec_backwards 0x06800f93 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site402 : Certified 402 2 (.STORE (168, r 31, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 402 = encdec_compressed_backwards 0xf57e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site404 : Certified 404 2 (.ITYPE (24, r 0, r 31, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 404 = encdec_compressed_backwards 0x4fe1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site406 : Certified 406 2 (.STORE (176, r 31, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 406 = encdec_compressed_backwards 0xf97e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site408 : Certified 408 2 (.STORE (272, r 22, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 408 = encdec_compressed_backwards 0xea5a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site410 : Certified 410 4 (.ITYPE (208, r 0, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 410 = encdec_backwards 0x0d000293 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site414 : Certified 414 2 (.STORE (280, r 5, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 414 = encdec_compressed_backwards 0xee16 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site416 : Certified 416 4 (.ITYPE (88, r 0, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 416 = encdec_backwards 0x05800293 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site420 : Certified 420 2 (.STORE (488, r 5, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 420 = encdec_compressed_backwards 0xf796 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site422 : Certified 422 2 (.ITYPE (112, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 422 = encdec_compressed_backwards 0x1888 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site424 : Certified 424 2 (.ITYPE (168, r 2, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 424 = encdec_compressed_backwards 0x112c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site426 : Certified 426 2 (.ITYPE (272, r 2, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 426 = encdec_compressed_backwards 0x0a10 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

end Quic.ExpandLabel.RISCV64
