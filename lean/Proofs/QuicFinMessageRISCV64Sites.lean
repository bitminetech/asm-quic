import Expected.QuicFinMessageRISCV64Program
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.FinMessage.RISCV64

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

open Quic.FinMessage.Registered

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (halfword (off+2) ++ halfword off)

def width (off : Nat) := if isRVC (halfword off) then 2 else 4

def Certified (off : Nat) (n : Nat) (i : instruction) : Prop :=
  off ∈ rvSites ∧ width off = n ∧ ∀ s : RAMMachine,
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    ∃ op, (decodeAt off).run s = .ok op s ∧ Quic.HeapFree.RISCV64.expand (expand op) = i

theorem site0 : Certified 0 2 (.ITYPE (-112, r 2, r 2, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 0 = encdec_compressed_backwards 0x7159 from rfl]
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

theorem site28 : Certified 28 2 (.RTYPE (r 10, r 0, r 19, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 28 = encdec_compressed_backwards 0x89aa from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site30 : Certified 30 2 (.ITYPE (20, r 0, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 30 = encdec_compressed_backwards 0x42d1 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site32 : Certified 32 4 (.STORE (0, r 5, r 19, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 32 = encdec_backwards 0x00598023 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site36 : Certified 36 4 (.STORE (1, r 0, r 19, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 36 = encdec_backwards 0x000980a3 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site40 : Certified 40 4 (.STORE (2, r 0, r 19, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 40 = encdec_backwards 0x00098123 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site44 : Certified 44 4 (.ITYPE (32, r 0, r 5, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 44 = encdec_backwards 0x02000293 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site48 : Certified 48 4 (.STORE (3, r 5, r 19, 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 48 = encdec_backwards 0x005981a3 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site52 : Certified 52 2 (.RTYPE (r 11, r 0, r 10, .ADD)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 52 = encdec_compressed_backwards 0x852e from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site54 : Certified 54 4 (.ITYPE (4, r 19, r 11, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 54 = encdec_backwards 0x00498593 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site58 : Certified 58 4 (.JAL (-2906, r 1)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 58 = encdec_backwards 0xca6ff0ef from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site62 : Certified 62 4 (.ITYPE (36, r 19, r 10, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s _ enabled
  rw [show decodeAt 62 = encdec_backwards 0x02498513 from rfl]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site66 : Certified 66 2 (.LOAD (0, r 2, r 1, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 66 = encdec_compressed_backwards 0x6082 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site68 : Certified 68 2 (.LOAD (8, r 2, r 8, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 68 = encdec_compressed_backwards 0x6422 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site70 : Certified 70 2 (.LOAD (16, r 2, r 9, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 70 = encdec_compressed_backwards 0x64c2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site72 : Certified 72 2 (.LOAD (24, r 2, r 18, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 72 = encdec_compressed_backwards 0x6962 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site74 : Certified 74 2 (.LOAD (32, r 2, r 19, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 74 = encdec_compressed_backwards 0x7982 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site76 : Certified 76 2 (.LOAD (40, r 2, r 20, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 76 = encdec_compressed_backwards 0x7a22 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site78 : Certified 78 2 (.LOAD (48, r 2, r 21, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 78 = encdec_compressed_backwards 0x7ac2 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site80 : Certified 80 2 (.LOAD (56, r 2, r 22, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 80 = encdec_compressed_backwards 0x7b62 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site82 : Certified 82 2 (.LOAD (64, r 2, r 23, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 82 = encdec_compressed_backwards 0x6b86 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site84 : Certified 84 2 (.LOAD (72, r 2, r 24, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 84 = encdec_compressed_backwards 0x6c26 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site86 : Certified 86 2 (.LOAD (80, r 2, r 25, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 86 = encdec_compressed_backwards 0x6cc6 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site88 : Certified 88 2 (.LOAD (88, r 2, r 26, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 88 = encdec_compressed_backwards 0x6d66 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site90 : Certified 90 2 (.LOAD (96, r 2, r 27, false, 8)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 90 = encdec_compressed_backwards 0x7d86 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site92 : Certified 92 2 (.ITYPE (112, r 2, r 2, .ADDI)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 92 = encdec_compressed_backwards 0x6165 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem site94 : Certified 94 2 (.JALR (0, r 1, r 0)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s enabled _
  rw [show decodeAt 94 = encdec_compressed_backwards 0x8082 from rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

end Quic.FinMessage.RISCV64
