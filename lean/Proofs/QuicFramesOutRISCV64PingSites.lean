import Proofs.QuicFramesOutRISCV64WritePing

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

theorem inst794 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 794).run s = .ok (.C_LI (2,rr 5)) s := by
  change (encdec_compressed_backwards 0x4289).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst796 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 796).run s = .ok (.BTYPE (58,rr 5,rr 18,.BNE)) s := by
  change (encdec_backwards 0x02591d63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst800 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 800).run s = .ok (.LOAD (8,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0084b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst804 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 804).run s = .ok (.C_LI (2,rr 6)) s := by
  change (encdec_compressed_backwards 0x4309).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst806 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 806).run s = .ok (.BTYPE (48,rr 6,rr 5,.BNE)) s := by
  change (encdec_backwards 0x02629863).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst854 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 854).run s = .ok (.LOAD (40,rr 21,rr 5,false,8)) s := by
  change (encdec_backwards 0x028ab283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst858 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 858).run s = .ok (.ITYPE (2,rr 5,rr 5,.ANDI)) s := by
  change (encdec_backwards 0x0022f293).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst862 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 862).run s = .ok (.BTYPE (96,rr 0,rr 5,.BNE)) s := by
  change (encdec_backwards 0x06029063).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst866 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 866).run s = .ok (.LOAD (0,rr 24,rr 5,false,8)) s := by
  change (encdec_backwards 0x000c3283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst870 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 870).run s = .ok (.ITYPE (8,rr 5,rr 5,.ANDI)) s := by
  change (encdec_backwards 0x0082f293).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst874 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 874).run s = .ok (.BTYPE (24,rr 0,rr 5,.BNE)) s := by
  change (encdec_backwards 0x00029c63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst878 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 878).run s = .ok (.C_LI (2,rr 6)) s := by
  change (encdec_compressed_backwards 0x4309).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst880 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 880).run s = .ok (.BTYPE (90,rr 6,rr 18,.BNE)) s := by
  change (encdec_backwards 0x04691d63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst884 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 884).run s = .ok (.LOAD (72,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0484b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst888 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 888).run s = .ok (.C_LUI (2,rr 31)) s := by
  change (encdec_compressed_backwards 0x6f89).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst890 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 890).run s = .ok (.RTYPE (rr 31,rr 5,rr 5,.AND)) s := by
  change (encdec_backwards 0x01f2f2b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst894 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 894).run s = .ok (.BTYPE (76,rr 0,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x04028663).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst898 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 898).run s = .ok (.BTYPE (72,rr 20,rr 19,.BGEU)) s := by
  change (encdec_backwards 0x0549f463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.FramesOut.RISCV64
