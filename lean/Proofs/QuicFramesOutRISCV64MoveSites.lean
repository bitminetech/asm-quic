import Proofs.QuicFramesOutCopy
import Proofs.QuicFramesOutRISCV64ThroughError

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst304 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 304).run s = .ok (.C_BEQZ (2, .Cregidx 2)) s := by
  change (encdec_compressed_backwards 0xc111).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst578 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 578).run s = .ok (.C_BEQZ (2, .Cregidx 2)) s := by
  change (encdec_compressed_backwards 0xc111).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst308 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 308).run s = .ok (.C_LDSP (22, rr 10)) s := by
  change (encdec_compressed_backwards 0x754a).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst582 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 582).run s = .ok (.C_LDSP (22, rr 10)) s := by
  change (encdec_compressed_backwards 0x754a).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst310 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 310).run s = .ok (.C_ADDI4SPN (.Cregidx 3, 42)) s := by
  change (encdec_compressed_backwards 0x112c).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst584 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 584).run s = .ok (.C_ADDI4SPN (.Cregidx 3, 42)) s := by
  change (encdec_compressed_backwards 0x112c).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst312 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 312).run s = .ok (.C_LDSP (20, rr 12)) s := by
  change (encdec_compressed_backwards 0x760a).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst586 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 586).run s = .ok (.C_LDSP (20, rr 12)) s := by
  change (encdec_compressed_backwards 0x760a).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst314 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 314).run s = .ok (.RTYPE (rr 11, rr 10, rr 13, .OR)) s := by
  change (encdec_backwards 0x00b566b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst588 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 588).run s = .ok (.RTYPE (rr 11, rr 10, rr 13, .OR)) s := by
  change (encdec_backwards 0x00b566b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst318 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 318).run s = .ok (.C_ANDI (7, .Cregidx 5)) s := by
  change (encdec_compressed_backwards 0x8a9d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst592 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 592).run s = .ok (.C_ANDI (7, .Cregidx 5)) s := by
  change (encdec_compressed_backwards 0x8a9d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst320 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 320).run s = .ok (.C_BNEZ (10, .Cregidx 5)) s := by
  change (encdec_compressed_backwards 0xea91).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst594 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 594).run s = .ok (.C_BNEZ (10, .Cregidx 5)) s := by
  change (encdec_compressed_backwards 0xea91).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst322 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 322).run s = .ok (.C_LI (8, rr 14)) s := by
  change (encdec_compressed_backwards 0x4721).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst596 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 596).run s = .ok (.C_LI (8, rr 14)) s := by
  change (encdec_compressed_backwards 0x4721).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst324 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 324).run s = .ok (.BTYPE (16, rr 14, rr 12, .BLTU)) s := by
  change (encdec_backwards 0x00e66863).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst598 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 598).run s = .ok (.BTYPE (16, rr 14, rr 12, .BLTU)) s := by
  change (encdec_backwards 0x00e66863).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst328 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 328).run s = .ok (.C_LD (0, .Cregidx 3, .Cregidx 7)) s := by
  change (encdec_compressed_backwards 0x619c).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst602 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 602).run s = .ok (.C_LD (0, .Cregidx 3, .Cregidx 7)) s := by
  change (encdec_compressed_backwards 0x619c).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst330 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 330).run s = .ok (.C_SD (0, .Cregidx 2, .Cregidx 7)) s := by
  change (encdec_compressed_backwards 0xe11c).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst604 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 604).run s = .ok (.C_SD (0, .Cregidx 2, .Cregidx 7)) s := by
  change (encdec_compressed_backwards 0xe11c).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst332 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 332).run s = .ok (.C_ADDI (8, rr 10)) s := by
  change (encdec_compressed_backwards 0x0521).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst606 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 606).run s = .ok (.C_ADDI (8, rr 10)) s := by
  change (encdec_compressed_backwards 0x0521).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst334 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 334).run s = .ok (.C_ADDI (8, rr 11)) s := by
  change (encdec_compressed_backwards 0x05a1).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst608 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 608).run s = .ok (.C_ADDI (8, rr 11)) s := by
  change (encdec_compressed_backwards 0x05a1).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst336 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 336).run s = .ok (.C_ADDI (-8, rr 12)) s := by
  change (encdec_compressed_backwards 0x1661).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst610 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 610).run s = .ok (.C_ADDI (-8, rr 12)) s := by
  change (encdec_compressed_backwards 0x1661).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst338 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 338).run s = .ok (.C_J (-7)) s := by
  change (encdec_compressed_backwards 0xbfcd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst612 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 612).run s = .ok (.C_J (-7)) s := by
  change (encdec_compressed_backwards 0xbfcd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst340 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 340).run s = .ok (.C_BEQZ (9, .Cregidx 4)) s := by
  change (encdec_compressed_backwards 0xca09).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst614 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 614).run s = .ok (.C_BEQZ (9, .Cregidx 4)) s := by
  change (encdec_compressed_backwards 0xca09).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst342 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 342).run s = .ok (.LOAD (0, rr 11, rr 15, true, 1)) s := by
  change (encdec_backwards 0x0005c783).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst616 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 616).run s = .ok (.LOAD (0, rr 11, rr 15, true, 1)) s := by
  change (encdec_backwards 0x0005c783).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst346 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 346).run s = .ok (.STORE (0, rr 15, rr 10, 1)) s := by
  change (encdec_backwards 0x00f50023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst620 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 620).run s = .ok (.STORE (0, rr 15, rr 10, 1)) s := by
  change (encdec_backwards 0x00f50023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst350 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 350).run s = .ok (.C_ADDI (1, rr 10)) s := by
  change (encdec_compressed_backwards 0x0505).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst624 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 624).run s = .ok (.C_ADDI (1, rr 10)) s := by
  change (encdec_compressed_backwards 0x0505).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst352 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 352).run s = .ok (.C_ADDI (1, rr 11)) s := by
  change (encdec_compressed_backwards 0x0585).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst626 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 626).run s = .ok (.C_ADDI (1, rr 11)) s := by
  change (encdec_compressed_backwards 0x0585).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst354 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 354).run s = .ok (.C_ADDI (-1, rr 12)) s := by
  change (encdec_compressed_backwards 0x167d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst628 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 628).run s = .ok (.C_ADDI (-1, rr 12)) s := by
  change (encdec_compressed_backwards 0x167d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst356 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 356).run s = .ok (.C_J (-8)) s := by
  change (encdec_compressed_backwards 0xbfc5).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst630 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 630).run s = .ok (.C_J (-8)) s := by
  change (encdec_compressed_backwards 0xbfc5).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

open Quic.FramesOut.Registered
open Quic.HeapFree.RISCV64 (reg)
open Quic.Put24.Contract (Load)

def putBegin : VarField → Nat
  | .error => 286
  | .offset => 560

def moveOp18 : instruction := .C_BEQZ (2, .Cregidx 2)
def moveOp22 : instruction := .C_LDSP (22, r 10)
def moveOp24 : instruction := .C_ADDI4SPN (.Cregidx 3, 42)
def moveOp26 : instruction := .C_LDSP (20, r 12)
def moveOp28 : instruction := .RTYPE (r 11, r 10, r 13, .OR)
def moveOp32 : instruction := .C_ANDI (7, .Cregidx 5)
def moveOp34 : instruction := .C_BNEZ (10, .Cregidx 5)
def moveOp36 : instruction := .C_LI (8, r 14)
def moveOp38 : instruction := .BTYPE (16, r 14, r 12, .BLTU)
def moveOp42 : instruction := .C_LD (0, .Cregidx 3, .Cregidx 7)
def moveOp44 : instruction := .C_SD (0, .Cregidx 2, .Cregidx 7)
def moveOp46 : instruction := .C_ADDI (8, r 10)
def moveOp48 : instruction := .C_ADDI (8, r 11)
def moveOp50 : instruction := .C_ADDI (-8, r 12)
def moveOp52 : instruction := .C_J (-7)
def moveOp54 : instruction := .C_BEQZ (9, .Cregidx 4)
def moveOp56 : instruction := .LOAD (0, r 11, r 15, true, 1)
def moveOp60 : instruction := .STORE (0, r 15, r 10, 1)
def moveOp64 : instruction := .C_ADDI (1, r 10)
def moveOp66 : instruction := .C_ADDI (1, r 11)
def moveOp68 : instruction := .C_ADDI (-1, r 12)
def moveOp70 : instruction := .C_J (-8)

theorem decodeMove18 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 18)) :
    (decodeAt (putBegin k + 18)).run s = .ok moveOp18 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst304 s en
  · exact inst578 s en

theorem decodeMove22 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 22)) :
    (decodeAt (putBegin k + 22)).run s = .ok moveOp22 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst308 s en
  · exact inst582 s en

theorem decodeMove24 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 24)) :
    (decodeAt (putBegin k + 24)).run s = .ok moveOp24 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst310 s en
  · exact inst584 s en

theorem decodeMove26 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 26)) :
    (decodeAt (putBegin k + 26)).run s = .ok moveOp26 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst312 s en
  · exact inst586 s en

theorem decodeMove28 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 28)) :
    (decodeAt (putBegin k + 28)).run s = .ok moveOp28 s := by
  have en := (e.controls _ h.frame).2.2
  cases k
  · exact inst314 s en
  · exact inst588 s en

theorem decodeMove32 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 32)) :
    (decodeAt (putBegin k + 32)).run s = .ok moveOp32 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst318 s en
  · exact inst592 s en

theorem decodeMove34 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 34)) :
    (decodeAt (putBegin k + 34)).run s = .ok moveOp34 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst320 s en
  · exact inst594 s en

theorem decodeMove36 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 36)) :
    (decodeAt (putBegin k + 36)).run s = .ok moveOp36 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst322 s en
  · exact inst596 s en

theorem decodeMove38 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 38)) :
    (decodeAt (putBegin k + 38)).run s = .ok moveOp38 s := by
  have en := (e.controls _ h.frame).2.2
  cases k
  · exact inst324 s en
  · exact inst598 s en

theorem decodeMove42 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 42)) :
    (decodeAt (putBegin k + 42)).run s = .ok moveOp42 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst328 s en
  · exact inst602 s en

theorem decodeMove44 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 44)) :
    (decodeAt (putBegin k + 44)).run s = .ok moveOp44 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst330 s en
  · exact inst604 s en

theorem decodeMove46 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 46)) :
    (decodeAt (putBegin k + 46)).run s = .ok moveOp46 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst332 s en
  · exact inst606 s en

theorem decodeMove48 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 48)) :
    (decodeAt (putBegin k + 48)).run s = .ok moveOp48 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst334 s en
  · exact inst608 s en

theorem decodeMove50 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 50)) :
    (decodeAt (putBegin k + 50)).run s = .ok moveOp50 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst336 s en
  · exact inst610 s en

theorem decodeMove52 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 52)) :
    (decodeAt (putBegin k + 52)).run s = .ok moveOp52 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst338 s en
  · exact inst612 s en

theorem decodeMove54 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 54)) :
    (decodeAt (putBegin k + 54)).run s = .ok moveOp54 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst340 s en
  · exact inst614 s en

theorem decodeMove56 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 56)) :
    (decodeAt (putBegin k + 56)).run s = .ok moveOp56 s := by
  have en := (e.controls _ h.frame).2.2
  cases k
  · exact inst342 s en
  · exact inst616 s en

theorem decodeMove60 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 60)) :
    (decodeAt (putBegin k + 60)).run s = .ok moveOp60 s := by
  have en := (e.controls _ h.frame).2.2
  cases k
  · exact inst346 s en
  · exact inst620 s en

theorem decodeMove64 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 64)) :
    (decodeAt (putBegin k + 64)).run s = .ok moveOp64 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst350 s en
  · exact inst624 s en

theorem decodeMove66 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 66)) :
    (decodeAt (putBegin k + 66)).run s = .ok moveOp66 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst352 s en
  · exact inst626 s en

theorem decodeMove68 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 68)) :
    (decodeAt (putBegin k + 68)).run s = .ok moveOp68 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst354 s en
  · exact inst628 s en

theorem decodeMove70 {s : RAMMachine} {l : Load .linuxRV} {a : Invocation} {k : VarField}
    (e : Loaded l a) (h : At (a := a) l s (putBegin k + 70)) :
    (decodeAt (putBegin k + 70)).run s = .ok moveOp70 s := by
  have en := (e.controls _ h.frame).2.1
  cases k
  · exact inst356 s en
  · exact inst630 s en

theorem atMove18 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 18)) (putBegin k + 18) s =
      ⟨address b (putBegin k + 18),fetchWidth (address b (putBegin k + 18)) (putBegin k + 18),[]⟩ := by
  cases k <;> rfl

theorem moveSite18 (k : VarField) :
    (putBegin k + 18) ∈ rvSites ∧ instructionWidth (putBegin k + 18) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc18 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp18) = .BTYPE (4,r 0,r 10,.BEQ) := by
  cases k <;> rfl

theorem moveTo18 (k : VarField) (b : Address) :
    address b (putBegin k + 18) + sign_extend (m := 64) (4 : BitVec 13) =
      address b (putBegin k + 22) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven18 (k : VarField) : (putBegin k + 22) % 2 = 0 := by
  cases k <;> decide +kernel

theorem atMove22 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 22)) (putBegin k + 22) s =
      ⟨address b (putBegin k + 22),fetchWidth (address b (putBegin k + 22)) (putBegin k + 22),[(.read,reg s .x2 + 176,8)]⟩ := by
  cases k <;> rfl

theorem moveSite22 (k : VarField) :
    (putBegin k + 22) ∈ rvSites ∧ instructionWidth (putBegin k + 22) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc22 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp22) = .LOAD (176,r 2,r 10,false,8) := by
  cases k <;> rfl

theorem atMove24 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 24)) (putBegin k + 24) s =
      ⟨address b (putBegin k + 24),fetchWidth (address b (putBegin k + 24)) (putBegin k + 24),[]⟩ := by
  cases k <;> rfl

theorem moveSite24 (k : VarField) :
    (putBegin k + 24) ∈ rvSites ∧ instructionWidth (putBegin k + 24) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc24 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp24) = .ITYPE (168,r 2,r 11,.ADDI) := by
  cases k <;> rfl

theorem atMove26 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 26)) (putBegin k + 26) s =
      ⟨address b (putBegin k + 26),fetchWidth (address b (putBegin k + 26)) (putBegin k + 26),[(.read,reg s .x2 + 160,8)]⟩ := by
  cases k <;> rfl

theorem moveSite26 (k : VarField) :
    (putBegin k + 26) ∈ rvSites ∧ instructionWidth (putBegin k + 26) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc26 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp26) = .LOAD (160,r 2,r 12,false,8) := by
  cases k <;> rfl

theorem atMove28 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 28)) (putBegin k + 28) s =
      ⟨address b (putBegin k + 28),fetchWidth (address b (putBegin k + 28)) (putBegin k + 28),[]⟩ := by
  cases k <;> rfl

theorem moveSite28 (k : VarField) :
    (putBegin k + 28) ∈ rvSites ∧ instructionWidth (putBegin k + 28) = 4 := by
  cases k <;> decide +kernel

theorem moveEnc28 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp28) = .RTYPE (r 11,r 10,r 13,.OR) := by
  cases k <;> rfl

theorem atMove32 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 32)) (putBegin k + 32) s =
      ⟨address b (putBegin k + 32),fetchWidth (address b (putBegin k + 32)) (putBegin k + 32),[]⟩ := by
  cases k <;> rfl

theorem moveSite32 (k : VarField) :
    (putBegin k + 32) ∈ rvSites ∧ instructionWidth (putBegin k + 32) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc32 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp32) = .ITYPE (7,r 13,r 13,.ANDI) := by
  cases k <;> rfl

theorem atMove34 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 34)) (putBegin k + 34) s =
      ⟨address b (putBegin k + 34),fetchWidth (address b (putBegin k + 34)) (putBegin k + 34),[]⟩ := by
  cases k <;> rfl

theorem moveSite34 (k : VarField) :
    (putBegin k + 34) ∈ rvSites ∧ instructionWidth (putBegin k + 34) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc34 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp34) = .BTYPE (20,r 0,r 13,.BNE) := by
  cases k <;> rfl

theorem moveTo34 (k : VarField) (b : Address) :
    address b (putBegin k + 34) + sign_extend (m := 64) (20 : BitVec 13) =
      address b (putBegin k + 54) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven34 (k : VarField) : (putBegin k + 54) % 2 = 0 := by
  cases k <;> decide +kernel

theorem atMove36 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 36)) (putBegin k + 36) s =
      ⟨address b (putBegin k + 36),fetchWidth (address b (putBegin k + 36)) (putBegin k + 36),[]⟩ := by
  cases k <;> rfl

theorem moveSite36 (k : VarField) :
    (putBegin k + 36) ∈ rvSites ∧ instructionWidth (putBegin k + 36) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc36 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp36) = .ITYPE (8,r 0,r 14,.ADDI) := by
  cases k <;> rfl

theorem atMove38 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 38)) (putBegin k + 38) s =
      ⟨address b (putBegin k + 38),fetchWidth (address b (putBegin k + 38)) (putBegin k + 38),[]⟩ := by
  cases k <;> rfl

theorem moveSite38 (k : VarField) :
    (putBegin k + 38) ∈ rvSites ∧ instructionWidth (putBegin k + 38) = 4 := by
  cases k <;> decide +kernel

theorem moveEnc38 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp38) = .BTYPE (16,r 14,r 12,.BLTU) := by
  cases k <;> rfl

theorem moveTo38 (k : VarField) (b : Address) :
    address b (putBegin k + 38) + sign_extend (m := 64) (16 : BitVec 13) =
      address b (putBegin k + 54) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven38 (k : VarField) : (putBegin k + 54) % 2 = 0 := by
  cases k <;> decide +kernel

theorem atMove42 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 42)) (putBegin k + 42) s =
      ⟨address b (putBegin k + 42),fetchWidth (address b (putBegin k + 42)) (putBegin k + 42),[(.read,reg s .x11,8)]⟩ := by
  cases k <;> rfl

theorem moveSite42 (k : VarField) :
    (putBegin k + 42) ∈ rvSites ∧ instructionWidth (putBegin k + 42) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc42 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp42) = .LOAD (0,r 11,r 15,false,8) := by
  cases k <;> rfl

theorem atMove44 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 44)) (putBegin k + 44) s =
      ⟨address b (putBegin k + 44),fetchWidth (address b (putBegin k + 44)) (putBegin k + 44),[(.write,reg s .x10,8)]⟩ := by
  cases k <;> rfl

theorem moveSite44 (k : VarField) :
    (putBegin k + 44) ∈ rvSites ∧ instructionWidth (putBegin k + 44) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc44 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp44) = .STORE (0,r 15,r 10,8) := by
  cases k <;> rfl

theorem atMove46 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 46)) (putBegin k + 46) s =
      ⟨address b (putBegin k + 46),fetchWidth (address b (putBegin k + 46)) (putBegin k + 46),[]⟩ := by
  cases k <;> rfl

theorem moveSite46 (k : VarField) :
    (putBegin k + 46) ∈ rvSites ∧ instructionWidth (putBegin k + 46) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc46 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp46) = .ITYPE (8,r 10,r 10,.ADDI) := by
  cases k <;> rfl

theorem atMove48 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 48)) (putBegin k + 48) s =
      ⟨address b (putBegin k + 48),fetchWidth (address b (putBegin k + 48)) (putBegin k + 48),[]⟩ := by
  cases k <;> rfl

theorem moveSite48 (k : VarField) :
    (putBegin k + 48) ∈ rvSites ∧ instructionWidth (putBegin k + 48) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc48 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp48) = .ITYPE (8,r 11,r 11,.ADDI) := by
  cases k <;> rfl

theorem atMove50 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 50)) (putBegin k + 50) s =
      ⟨address b (putBegin k + 50),fetchWidth (address b (putBegin k + 50)) (putBegin k + 50),[]⟩ := by
  cases k <;> rfl

theorem moveSite50 (k : VarField) :
    (putBegin k + 50) ∈ rvSites ∧ instructionWidth (putBegin k + 50) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc50 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp50) = .ITYPE (-8,r 12,r 12,.ADDI) := by
  cases k <;> rfl

theorem atMove52 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 52)) (putBegin k + 52) s =
      ⟨address b (putBegin k + 52),fetchWidth (address b (putBegin k + 52)) (putBegin k + 52),[]⟩ := by
  cases k <;> rfl

theorem moveSite52 (k : VarField) :
    (putBegin k + 52) ∈ rvSites ∧ instructionWidth (putBegin k + 52) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc52 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp52) = .JAL (-14,r 0) := by
  cases k <;> rfl

theorem moveTo52 (k : VarField) (b : Address) :
    address b (putBegin k + 52) + sign_extend (m := 64) (-14 : BitVec 21) =
      address b (putBegin k + 38) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven52 (k : VarField) : (putBegin k + 38) % 2 = 0 := by
  cases k <;> decide +kernel

theorem atMove54 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 54)) (putBegin k + 54) s =
      ⟨address b (putBegin k + 54),fetchWidth (address b (putBegin k + 54)) (putBegin k + 54),[]⟩ := by
  cases k <;> rfl

theorem moveSite54 (k : VarField) :
    (putBegin k + 54) ∈ rvSites ∧ instructionWidth (putBegin k + 54) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc54 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp54) = .BTYPE (18,r 0,r 12,.BEQ) := by
  cases k <;> rfl

theorem moveTo54 (k : VarField) (b : Address) :
    address b (putBegin k + 54) + sign_extend (m := 64) (18 : BitVec 13) =
      address b (putBegin k + 72) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven54 (k : VarField) : (putBegin k + 72) % 2 = 0 := by
  cases k <;> decide +kernel

theorem atMove56 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 56)) (putBegin k + 56) s =
      ⟨address b (putBegin k + 56),fetchWidth (address b (putBegin k + 56)) (putBegin k + 56),[(.read,reg s .x11,1)]⟩ := by
  cases k <;> rfl

theorem moveSite56 (k : VarField) :
    (putBegin k + 56) ∈ rvSites ∧ instructionWidth (putBegin k + 56) = 4 := by
  cases k <;> decide +kernel

theorem moveEnc56 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp56) = .LOAD (0,r 11,r 15,true,1) := by
  cases k <;> rfl

theorem atMove60 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 60)) (putBegin k + 60) s =
      ⟨address b (putBegin k + 60),fetchWidth (address b (putBegin k + 60)) (putBegin k + 60),[(.write,reg s .x10,1)]⟩ := by
  cases k <;> rfl

theorem moveSite60 (k : VarField) :
    (putBegin k + 60) ∈ rvSites ∧ instructionWidth (putBegin k + 60) = 4 := by
  cases k <;> decide +kernel

theorem moveEnc60 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp60) = .STORE (0,r 15,r 10,1) := by
  cases k <;> rfl

theorem atMove64 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 64)) (putBegin k + 64) s =
      ⟨address b (putBegin k + 64),fetchWidth (address b (putBegin k + 64)) (putBegin k + 64),[]⟩ := by
  cases k <;> rfl

theorem moveSite64 (k : VarField) :
    (putBegin k + 64) ∈ rvSites ∧ instructionWidth (putBegin k + 64) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc64 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp64) = .ITYPE (1,r 10,r 10,.ADDI) := by
  cases k <;> rfl

theorem atMove66 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 66)) (putBegin k + 66) s =
      ⟨address b (putBegin k + 66),fetchWidth (address b (putBegin k + 66)) (putBegin k + 66),[]⟩ := by
  cases k <;> rfl

theorem moveSite66 (k : VarField) :
    (putBegin k + 66) ∈ rvSites ∧ instructionWidth (putBegin k + 66) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc66 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp66) = .ITYPE (1,r 11,r 11,.ADDI) := by
  cases k <;> rfl

theorem atMove68 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 68)) (putBegin k + 68) s =
      ⟨address b (putBegin k + 68),fetchWidth (address b (putBegin k + 68)) (putBegin k + 68),[]⟩ := by
  cases k <;> rfl

theorem moveSite68 (k : VarField) :
    (putBegin k + 68) ∈ rvSites ∧ instructionWidth (putBegin k + 68) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc68 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp68) = .ITYPE (-1,r 12,r 12,.ADDI) := by
  cases k <;> rfl

theorem atMove70 (k : VarField) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 70)) (putBegin k + 70) s =
      ⟨address b (putBegin k + 70),fetchWidth (address b (putBegin k + 70)) (putBegin k + 70),[]⟩ := by
  cases k <;> rfl

theorem moveSite70 (k : VarField) :
    (putBegin k + 70) ∈ rvSites ∧ instructionWidth (putBegin k + 70) = 2 := by
  cases k <;> decide +kernel

theorem moveEnc70 (k : VarField) :
    Quic.HeapFree.RISCV64.expand (expand moveOp70) = .JAL (-16,r 0) := by
  cases k <;> rfl

theorem moveTo70 (k : VarField) (b : Address) :
    address b (putBegin k + 70) + sign_extend (m := 64) (-16 : BitVec 21) =
      address b (putBegin k + 54) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven70 (k : VarField) : (putBegin k + 54) % 2 = 0 := by
  cases k <;> decide +kernel

end Quic.FramesOut.RISCV64
