import Expected.QuicInitialDeriveRISCV64Program
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.InitialDerive.RISCV64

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

open Quic.InitialDerive.Registered

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (halfword (off+2) ++ halfword off)

def width (off : Nat) := if isRVC (halfword off) then 2 else 4

def Certified (off : Nat) (n : Nat) (i : instruction) : Prop :=
  off ∈ rvSites ∧ width off = n ∧ ∀ s : RAMMachine,
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    ∃ op, (decodeAt off).run s = .ok op s ∧ Quic.HeapFree.RISCV64.expand (expand op) = i

theorem site0 : Certified 0 2 (.ITYPE (-416, r 2, r 2, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 0 = encdec_compressed_backwards 0x7125 from rfl]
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

theorem site28 : Certified 28 2 (.RTYPE (r 10, r 0, r 18, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 28 = encdec_compressed_backwards 0x892a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site30 : Certified 30 2 (.RTYPE (r 11, r 0, r 9, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 30 = encdec_compressed_backwards 0x84ae from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site32 : Certified 32 4 (.LOAD (0, r 9, r 19, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 32 = encdec_backwards 0x0004b983 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site36 : Certified 36 2 (.ITYPE (20, r 0, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 36 = encdec_compressed_backwards 0x42d1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site38 : Certified 38 2 (.STORE (128, r 5, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 38 = encdec_compressed_backwards 0xe116 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site40 : Certified 40 4 (.ITYPE (48, r 0, r 31, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 40 = encdec_backwards 0x03000f93 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site44 : Certified 44 2 (.STORE (112, r 31, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 44 = encdec_compressed_backwards 0xf8fe from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site46 : Certified 46 2 (.ITYPE (24, r 0, r 31, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 46 = encdec_compressed_backwards 0x4fe1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site48 : Certified 48 2 (.STORE (120, r 31, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 48 = encdec_compressed_backwards 0xfcfe from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site50 : Certified 50 2 (.ITYPE (136, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 50 = encdec_compressed_backwards 0x0128 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site52 : Certified 52 4 (.UTYPE (1, r 11, .AUIPC)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 52 = encdec_backwards 0x00001597 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site56 : Certified 56 4 (.ITYPE (-276, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 56 = encdec_backwards 0xeec58593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site60 : Certified 60 2 (.ITYPE (20, r 0, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 60 = encdec_compressed_backwards 0x4651 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site62 : Certified 62 2 (.STORE (400, r 12, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 62 = encdec_compressed_backwards 0xeb32 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site64 : Certified 64 2 (.RTYPE (r 10, r 12, r 12, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 64 = encdec_compressed_backwards 0x962a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site66 : Certified 66 2 (.STORE (408, r 12, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 66 = encdec_compressed_backwards 0xef32 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site68 : Certified 68 4 (.RTYPE (r 11, r 10, r 12, .OR)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 68 = encdec_backwards 0x00b56633 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site72 : Certified 72 2 (.ITYPE (7, r 12, r 12, .ANDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 72 = encdec_compressed_backwards 0x8a1d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site74 : Certified 74 2 (.BTYPE (12, r 0, r 12, .BNE)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 74 = encdec_compressed_backwards 0xe611 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site76 : Certified 76 2 (.ITYPE (400, r 2, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 76 = encdec_compressed_backwards 0x0b10 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site78 : Certified 78 4 (.JAL (-3038, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 78 = encdec_backwards 0xc22ff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site82 : Certified 82 2 (.LOAD (408, r 2, r 10, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 82 = encdec_compressed_backwards 0x657a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site84 : Certified 84 2 (.JAL (48, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 84 = encdec_compressed_backwards 0xa805 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site86 : Certified 86 2 (.LOAD (400, r 2, r 12, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 86 = encdec_compressed_backwards 0x665a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site88 : Certified 88 4 (.RTYPE (r 11, r 10, r 13, .OR)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 88 = encdec_backwards 0x00b566b3 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site92 : Certified 92 2 (.ITYPE (7, r 13, r 13, .ANDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 92 = encdec_compressed_backwards 0x8a9d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site94 : Certified 94 2 (.BTYPE (20, r 0, r 13, .BNE)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 94 = encdec_compressed_backwards 0xea91 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site96 : Certified 96 2 (.ITYPE (8, r 0, r 14, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 96 = encdec_compressed_backwards 0x4721 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site98 : Certified 98 4 (.BTYPE (16, r 14, r 12, .BLTU)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 98 = encdec_backwards 0x00e66863 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site102 : Certified 102 2 (.LOAD (0, r 11, r 15, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 102 = encdec_compressed_backwards 0x619c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site104 : Certified 104 2 (.STORE (0, r 15, r 10, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 104 = encdec_compressed_backwards 0xe11c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site106 : Certified 106 2 (.ITYPE (8, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 106 = encdec_compressed_backwards 0x0521 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site108 : Certified 108 2 (.ITYPE (8, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 108 = encdec_compressed_backwards 0x05a1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site110 : Certified 110 2 (.ITYPE (-8, r 12, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 110 = encdec_compressed_backwards 0x1661 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site112 : Certified 112 2 (.JAL (-14, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 112 = encdec_compressed_backwards 0xbfcd from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site114 : Certified 114 2 (.BTYPE (18, r 0, r 12, .BEQ)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 114 = encdec_compressed_backwards 0xca09 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site116 : Certified 116 4 (.LOAD (0, r 11, r 15, true, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 116 = encdec_backwards 0x0005c783 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site120 : Certified 120 4 (.STORE (0, r 15, r 10, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 120 = encdec_backwards 0x00f50023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site124 : Certified 124 2 (.ITYPE (1, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 124 = encdec_compressed_backwards 0x0505 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site126 : Certified 126 2 (.ITYPE (1, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 126 = encdec_compressed_backwards 0x0585 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site128 : Certified 128 2 (.ITYPE (-1, r 12, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 128 = encdec_compressed_backwards 0x167d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site130 : Certified 130 2 (.JAL (-16, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 130 = encdec_compressed_backwards 0xbfc5 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site132 : Certified 132 2 (.STORE (176, r 19, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 132 = encdec_compressed_backwards 0xf94e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site134 : Certified 134 4 (.ITYPE (48, r 0, r 31, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 134 = encdec_backwards 0x03000f93 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site138 : Certified 138 2 (.STORE (160, r 31, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 138 = encdec_compressed_backwards 0xf17e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site140 : Certified 140 2 (.ITYPE (24, r 0, r 31, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 140 = encdec_compressed_backwards 0x4fe1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site142 : Certified 142 2 (.STORE (168, r 31, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 142 = encdec_compressed_backwards 0xf57e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site144 : Certified 144 2 (.ITYPE (184, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 144 = encdec_compressed_backwards 0x1928 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site146 : Certified 146 4 (.ITYPE (8, r 9, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 146 = encdec_backwards 0x00848593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site150 : Certified 150 2 (.RTYPE (r 19, r 0, r 12, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 150 = encdec_compressed_backwards 0x864e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site152 : Certified 152 2 (.STORE (400, r 12, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 152 = encdec_compressed_backwards 0xeb32 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site154 : Certified 154 2 (.RTYPE (r 10, r 12, r 12, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 154 = encdec_compressed_backwards 0x962a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site156 : Certified 156 2 (.STORE (408, r 12, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 156 = encdec_compressed_backwards 0xef32 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site158 : Certified 158 4 (.RTYPE (r 11, r 10, r 12, .OR)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 158 = encdec_backwards 0x00b56633 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site162 : Certified 162 2 (.ITYPE (7, r 12, r 12, .ANDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 162 = encdec_compressed_backwards 0x8a1d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site164 : Certified 164 2 (.BTYPE (12, r 0, r 12, .BNE)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 164 = encdec_compressed_backwards 0xe611 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site166 : Certified 166 2 (.ITYPE (400, r 2, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 166 = encdec_compressed_backwards 0x0b10 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site168 : Certified 168 4 (.JAL (-3128, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 168 = encdec_backwards 0xbc8ff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site172 : Certified 172 2 (.LOAD (408, r 2, r 10, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 172 = encdec_compressed_backwards 0x657a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site174 : Certified 174 2 (.JAL (48, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 174 = encdec_compressed_backwards 0xa805 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site176 : Certified 176 2 (.LOAD (400, r 2, r 12, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 176 = encdec_compressed_backwards 0x665a from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site178 : Certified 178 4 (.RTYPE (r 11, r 10, r 13, .OR)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 178 = encdec_backwards 0x00b566b3 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site182 : Certified 182 2 (.ITYPE (7, r 13, r 13, .ANDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 182 = encdec_compressed_backwards 0x8a9d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site184 : Certified 184 2 (.BTYPE (20, r 0, r 13, .BNE)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 184 = encdec_compressed_backwards 0xea91 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site186 : Certified 186 2 (.ITYPE (8, r 0, r 14, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 186 = encdec_compressed_backwards 0x4721 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site188 : Certified 188 4 (.BTYPE (16, r 14, r 12, .BLTU)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 188 = encdec_backwards 0x00e66863 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site192 : Certified 192 2 (.LOAD (0, r 11, r 15, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 192 = encdec_compressed_backwards 0x619c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site194 : Certified 194 2 (.STORE (0, r 15, r 10, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 194 = encdec_compressed_backwards 0xe11c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site196 : Certified 196 2 (.ITYPE (8, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 196 = encdec_compressed_backwards 0x0521 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site198 : Certified 198 2 (.ITYPE (8, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 198 = encdec_compressed_backwards 0x05a1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site200 : Certified 200 2 (.ITYPE (-8, r 12, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 200 = encdec_compressed_backwards 0x1661 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site202 : Certified 202 2 (.JAL (-14, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 202 = encdec_compressed_backwards 0xbfcd from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site204 : Certified 204 2 (.BTYPE (18, r 0, r 12, .BEQ)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 204 = encdec_compressed_backwards 0xca09 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site206 : Certified 206 4 (.LOAD (0, r 11, r 15, true, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 206 = encdec_backwards 0x0005c783 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site210 : Certified 210 4 (.STORE (0, r 15, r 10, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 210 = encdec_backwards 0x00f50023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site214 : Certified 214 2 (.ITYPE (1, r 10, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 214 = encdec_compressed_backwards 0x0505 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site216 : Certified 216 2 (.ITYPE (1, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 216 = encdec_compressed_backwards 0x0585 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site218 : Certified 218 2 (.ITYPE (-1, r 12, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 218 = encdec_compressed_backwards 0x167d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site220 : Certified 220 2 (.JAL (-16, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 220 = encdec_compressed_backwards 0xbfc5 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site222 : Certified 222 4 (.ITYPE (128, r 0, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 222 = encdec_backwards 0x08000293 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site226 : Certified 226 2 (.STORE (272, r 5, r 2, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 226 = encdec_compressed_backwards 0xea16 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site228 : Certified 228 2 (.ITYPE (112, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 228 = encdec_compressed_backwards 0x1888 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site230 : Certified 230 2 (.ITYPE (160, r 2, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 230 = encdec_compressed_backwards 0x110c from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site232 : Certified 232 2 (.ITYPE (272, r 2, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 232 = encdec_compressed_backwards 0x0a10 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site234 : Certified 234 2 (.ITYPE (208, r 2, r 13, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 234 = encdec_compressed_backwards 0x0994 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site236 : Certified 236 4 (.JAL (62964, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 236 = encdec_backwards 0x5f40f0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site240 : Certified 240 2 (.ITYPE (208, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 240 = encdec_compressed_backwards 0x0988 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site242 : Certified 242 4 (.UTYPE (1, r 11, .AUIPC)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 242 = encdec_backwards 0x00001597 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site246 : Certified 246 4 (.ITYPE (-446, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 246 = encdec_backwards 0xe4258593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site250 : Certified 250 2 (.ITYPE (9, r 0, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 250 = encdec_compressed_backwards 0x4625 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site252 : Certified 252 2 (.ITYPE (0, r 0, r 13, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 252 = encdec_compressed_backwards 0x4681 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site254 : Certified 254 2 (.ITYPE (0, r 0, r 14, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 254 = encdec_compressed_backwards 0x4701 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site256 : Certified 256 4 (.ITYPE (32, r 0, r 15, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 256 = encdec_backwards 0x02000793 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site260 : Certified 260 4 (.ITYPE (240, r 2, r 16, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 260 = encdec_backwards 0x0f010813 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site264 : Certified 264 4 (.JAL (-1064, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 264 = encdec_backwards 0xbd9ff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site268 : Certified 268 2 (.ITYPE (240, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 268 = encdec_compressed_backwards 0x1988 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site270 : Certified 270 2 (.RTYPE (r 18, r 0, r 11, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 270 = encdec_compressed_backwards 0x85ca from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site272 : Certified 272 4 (.JAL (-512, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 272 = encdec_backwards 0xe01ff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site276 : Certified 276 2 (.ITYPE (208, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 276 = encdec_compressed_backwards 0x0988 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site278 : Certified 278 4 (.UTYPE (1, r 11, .AUIPC)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 278 = encdec_backwards 0x00001597 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site282 : Certified 282 4 (.ITYPE (-473, r 11, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 282 = encdec_backwards 0xe2758593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site286 : Certified 286 2 (.ITYPE (9, r 0, r 12, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 286 = encdec_compressed_backwards 0x4625 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site288 : Certified 288 2 (.ITYPE (0, r 0, r 13, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 288 = encdec_compressed_backwards 0x4681 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site290 : Certified 290 2 (.ITYPE (0, r 0, r 14, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 290 = encdec_compressed_backwards 0x4701 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site292 : Certified 292 4 (.ITYPE (32, r 0, r 15, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 292 = encdec_backwards 0x02000793 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site296 : Certified 296 4 (.ITYPE (240, r 2, r 16, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 296 = encdec_backwards 0x0f010813 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site300 : Certified 300 4 (.JAL (-1100, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 300 = encdec_backwards 0xbb5ff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site304 : Certified 304 2 (.ITYPE (240, r 2, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 304 = encdec_compressed_backwards 0x1988 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site306 : Certified 306 4 (.ITYPE (48, r 18, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 306 = encdec_backwards 0x03090593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site310 : Certified 310 4 (.JAL (-550, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 310 = encdec_backwards 0xddbff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site314 : Certified 314 2 (.LOAD (0, r 2, r 1, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 314 = encdec_compressed_backwards 0x6082 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site316 : Certified 316 2 (.LOAD (8, r 2, r 8, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 316 = encdec_compressed_backwards 0x6422 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site318 : Certified 318 2 (.LOAD (16, r 2, r 9, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 318 = encdec_compressed_backwards 0x64c2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site320 : Certified 320 2 (.LOAD (24, r 2, r 18, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 320 = encdec_compressed_backwards 0x6962 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site322 : Certified 322 2 (.LOAD (32, r 2, r 19, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 322 = encdec_compressed_backwards 0x7982 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site324 : Certified 324 2 (.LOAD (40, r 2, r 20, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 324 = encdec_compressed_backwards 0x7a22 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site326 : Certified 326 2 (.LOAD (48, r 2, r 21, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 326 = encdec_compressed_backwards 0x7ac2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site328 : Certified 328 2 (.LOAD (56, r 2, r 22, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 328 = encdec_compressed_backwards 0x7b62 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site330 : Certified 330 2 (.LOAD (64, r 2, r 23, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 330 = encdec_compressed_backwards 0x6b86 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site332 : Certified 332 2 (.LOAD (72, r 2, r 24, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 332 = encdec_compressed_backwards 0x6c26 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site334 : Certified 334 2 (.LOAD (80, r 2, r 25, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 334 = encdec_compressed_backwards 0x6cc6 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site336 : Certified 336 2 (.LOAD (88, r 2, r 26, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 336 = encdec_compressed_backwards 0x6d66 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site338 : Certified 338 2 (.LOAD (96, r 2, r 27, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 338 = encdec_compressed_backwards 0x7d86 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site340 : Certified 340 2 (.ITYPE (416, r 2, r 2, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 340 = encdec_compressed_backwards 0x611d from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site342 : Certified 342 2 (.JALR (0, r 1, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 342 = encdec_compressed_backwards 0x8082 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

end Quic.InitialDerive.RISCV64
