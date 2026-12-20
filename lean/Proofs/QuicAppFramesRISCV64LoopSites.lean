import Proofs.QuicAppFramesRISCV64Moving

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst332 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 332).run s = .ok (.LOAD (0,rr 12,rr 13,true,1)) s := by
  change (encdec_backwards 0x00064683).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst336 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 336).run s = .ok (.STORE (0,rr 13,rr 19,1)) s := by
  change (encdec_backwards 0x00d98023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst340 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 340).run s = .ok (.C_ADDI (1,rr 12)) s := by
  change (encdec_compressed_backwards 0x0605).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst342 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 342).run s = .ok (.C_ADDI (1,rr 19)) s := by
  change (encdec_compressed_backwards 0x0985).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst344 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 344).run s = .ok (.C_ADDI (63,rr 11)) s := by
  change (encdec_compressed_backwards 0x15fd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst346 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 346).run s = .ok (.C_BNEZ (249,.Cregidx 3)) s := by
  change (encdec_compressed_backwards 0xf9ed).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst454 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 454).run s = .ok (.LOAD (0,rr 12,rr 13,true,1)) s := by
  change (encdec_backwards 0x00064683).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst458 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 458).run s = .ok (.STORE (0,rr 13,rr 19,1)) s := by
  change (encdec_backwards 0x00d98023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst462 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 462).run s = .ok (.C_ADDI (1,rr 12)) s := by
  change (encdec_compressed_backwards 0x0605).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst464 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 464).run s = .ok (.C_ADDI (1,rr 19)) s := by
  change (encdec_compressed_backwards 0x0985).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst466 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 466).run s = .ok (.C_ADDI (63,rr 11)) s := by
  change (encdec_compressed_backwards 0x15fd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst468 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 468).run s = .ok (.C_BNEZ (249,.Cregidx 3)) s := by
  change (encdec_compressed_backwards 0xf9ed).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst582 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 582).run s = .ok (.LOAD (0,rr 12,rr 13,true,1)) s := by
  change (encdec_backwards 0x00064683).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst586 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 586).run s = .ok (.STORE (0,rr 13,rr 19,1)) s := by
  change (encdec_backwards 0x00d98023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst590 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 590).run s = .ok (.C_ADDI (1,rr 12)) s := by
  change (encdec_compressed_backwards 0x0605).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst592 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 592).run s = .ok (.C_ADDI (1,rr 19)) s := by
  change (encdec_compressed_backwards 0x0985).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst594 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 594).run s = .ok (.C_ADDI (63,rr 11)) s := by
  change (encdec_compressed_backwards 0x15fd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst596 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 596).run s = .ok (.C_BNEZ (249,.Cregidx 3)) s := by
  change (encdec_compressed_backwards 0xf9ed).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

open Quic.AppFrames.Registered

theorem decodeLoop0 (j : Field) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (loopPC j + 0)).run s = .ok (.LOAD (0,rr 12,rr 13,true,1)) s := by
  cases j
  · exact inst332 s enabled
  · exact inst454 s enabled
  · exact inst582 s enabled

theorem decodeLoop4 (j : Field) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (loopPC j + 4)).run s = .ok (.STORE (0,rr 13,rr 19,1)) s := by
  cases j
  · exact inst336 s enabled
  · exact inst458 s enabled
  · exact inst586 s enabled

theorem decodeLoop8 (j : Field) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (loopPC j + 8)).run s = .ok (.C_ADDI (1,rr 12)) s := by
  cases j
  · exact inst340 s enabled
  · exact inst462 s enabled
  · exact inst590 s enabled

theorem decodeLoop10 (j : Field) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (loopPC j + 10)).run s = .ok (.C_ADDI (1,rr 19)) s := by
  cases j
  · exact inst342 s enabled
  · exact inst464 s enabled
  · exact inst592 s enabled

theorem decodeLoop12 (j : Field) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (loopPC j + 12)).run s = .ok (.C_ADDI (63,rr 11)) s := by
  cases j
  · exact inst344 s enabled
  · exact inst466 s enabled
  · exact inst594 s enabled

theorem decodeLoop14 (j : Field) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (loopPC j + 14)).run s = .ok (.C_BNEZ (249,.Cregidx 3)) s := by
  cases j
  · exact inst346 s enabled
  · exact inst468 s enabled
  · exact inst596 s enabled

end Quic.AppFrames.RISCV64
