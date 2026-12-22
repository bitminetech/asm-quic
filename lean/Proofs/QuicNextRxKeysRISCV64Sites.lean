import Expected.QuicNextRxKeysRISCV64Program
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.NextRxKeys.RISCV64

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

open Quic.NextRxKeys.Registered

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (halfword (off+2) ++ halfword off)

def width (off : Nat) := if isRVC (halfword off) then 2 else 4

def Certified (off : Nat) (n : Nat) (i : instruction) : Prop :=
  off ∈ rvSites ∧ width off = n ∧ ∀ s : RAMMachine,
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    ∃ op, (decodeAt off).run s = .ok op s ∧ Quic.HeapFree.RISCV64.expand (expand op) = i

theorem site0 : Certified 0 2 (.ITYPE (-192, r 2, r 2, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 0 = encdec_compressed_backwards 0x7131 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site2 : Certified 2 2 (.STORE (0, r 1, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 2 = encdec_compressed_backwards 0xe006 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site4 : Certified 4 2 (.STORE (8, r 8, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 4 = encdec_compressed_backwards 0xe422 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site6 : Certified 6 2 (.STORE (16, r 9, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 6 = encdec_compressed_backwards 0xe826 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site8 : Certified 8 2 (.STORE (24, r 18, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 8 = encdec_compressed_backwards 0xec4a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site10 : Certified 10 2 (.STORE (32, r 19, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 10 = encdec_compressed_backwards 0xf04e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site12 : Certified 12 2 (.STORE (40, r 20, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 12 = encdec_compressed_backwards 0xf452 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site14 : Certified 14 2 (.STORE (48, r 21, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 14 = encdec_compressed_backwards 0xf856 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site16 : Certified 16 2 (.STORE (56, r 22, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 16 = encdec_compressed_backwards 0xfc5a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site18 : Certified 18 2 (.STORE (64, r 23, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 18 = encdec_compressed_backwards 0xe0de from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site20 : Certified 20 2 (.STORE (72, r 24, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 20 = encdec_compressed_backwards 0xe4e2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site22 : Certified 22 2 (.STORE (80, r 25, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 22 = encdec_compressed_backwards 0xe8e6 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site24 : Certified 24 2 (.STORE (88, r 26, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 24 = encdec_compressed_backwards 0xecea from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site26 : Certified 26 2 (.STORE (96, r 27, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 26 = encdec_compressed_backwards 0xf0ee from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site28 : Certified 28 4 (.LOAD (16, r 9, r 5, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 28 = encdec_backwards 0x0104b283 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site32 : Certified 32 4 (.ITYPE (1832, r 9, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 32 = encdec_backwards 0x72848513 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site36 : Certified 36 4 (.BTYPE (8, r 0, r 5, .BNE)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 36 = encdec_backwards 0x00029463 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site40 : Certified 40 4 (.ITYPE (32, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 40 = encdec_backwards 0x02050513 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site44 : Certified 44 4 (.UTYPE (3, r 11, .AUIPC)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 44 = encdec_backwards 0x00003597 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site48 : Certified 48 4 (.ITYPE (1651, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 48 = encdec_backwards 0x67358593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site52 : Certified 52 2 (.ITYPE (7, r 0, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 52 = encdec_compressed_backwards 0x461d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site54 : Certified 54 2 (.ITYPE (0, r 0, r 13, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 54 = encdec_compressed_backwards 0x4681 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site56 : Certified 56 2 (.ITYPE (0, r 0, r 14, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 56 = encdec_compressed_backwards 0x4701 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site58 : Certified 58 4 (.ITYPE (32, r 0, r 15, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 58 = encdec_backwards 0x02000793 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site62 : Certified 62 4 (.ITYPE (112, r 2, r 16, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 62 = encdec_backwards 0x07010813 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site66 : Certified 66 4 (.JAL (-16066, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 66 = encdec_backwards 0x93efc0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site70 : Certified 70 2 (.ITYPE (112, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 70 = encdec_compressed_backwards 0x1888 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site72 : Certified 72 4 (.ITYPE (1896, r 9, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 72 = encdec_backwards 0x76848593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site76 : Certified 76 4 (.JAL (-15516, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 76 = encdec_backwards 0xb64fc0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site80 : Certified 80 4 (.ITYPE (1640, r 9, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 80 = encdec_backwards 0x66848293 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site84 : Certified 84 4 (.LOAD (0, r 5, r 6, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 84 = encdec_backwards 0x0002b303 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site88 : Certified 88 4 (.LOAD (8, r 5, r 7, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 88 = encdec_backwards 0x0082b383 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site92 : Certified 92 4 (.ITYPE (1928, r 9, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 92 = encdec_backwards 0x78848293 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site96 : Certified 96 4 (.STORE (0, r 6, r 5, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 96 = encdec_backwards 0x0062b023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site100 : Certified 100 4 (.STORE (8, r 7, r 5, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 100 = encdec_backwards 0x0072b423 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site104 : Certified 104 2 (.LOAD (0, r 2, r 1, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 104 = encdec_compressed_backwards 0x6082 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site106 : Certified 106 2 (.LOAD (8, r 2, r 8, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 106 = encdec_compressed_backwards 0x6422 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site108 : Certified 108 2 (.LOAD (16, r 2, r 9, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 108 = encdec_compressed_backwards 0x64c2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site110 : Certified 110 2 (.LOAD (24, r 2, r 18, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 110 = encdec_compressed_backwards 0x6962 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site112 : Certified 112 2 (.LOAD (32, r 2, r 19, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 112 = encdec_compressed_backwards 0x7982 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site114 : Certified 114 2 (.LOAD (40, r 2, r 20, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 114 = encdec_compressed_backwards 0x7a22 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site116 : Certified 116 2 (.LOAD (48, r 2, r 21, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 116 = encdec_compressed_backwards 0x7ac2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site118 : Certified 118 2 (.LOAD (56, r 2, r 22, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 118 = encdec_compressed_backwards 0x7b62 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site120 : Certified 120 2 (.LOAD (64, r 2, r 23, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 120 = encdec_compressed_backwards 0x6b86 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site122 : Certified 122 2 (.LOAD (72, r 2, r 24, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 122 = encdec_compressed_backwards 0x6c26 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site124 : Certified 124 2 (.LOAD (80, r 2, r 25, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 124 = encdec_compressed_backwards 0x6cc6 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site126 : Certified 126 2 (.LOAD (88, r 2, r 26, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 126 = encdec_compressed_backwards 0x6d66 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site128 : Certified 128 2 (.LOAD (96, r 2, r 27, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 128 = encdec_compressed_backwards 0x7d86 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site130 : Certified 130 2 (.ITYPE (192, r 2, r 2, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 130 = encdec_compressed_backwards 0x6129 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site132 : Certified 132 2 (.JALR (0, r 1, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 132 = encdec_compressed_backwards 0x8082 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

end Quic.NextRxKeys.RISCV64
