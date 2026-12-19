import Proofs.QuicTPReadRISCV64IntegerField

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem limitOpDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 396).run s = .ok (.C_LI (1,rr 5)) s := by
  change (encdec_compressed_backwards 0x4285).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 398).run s = .ok (.BTYPE (8,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode2 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 406).run s = .ok (.C_LI (3,rr 5)) s := by
  change (encdec_compressed_backwards 0x428d).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode3 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 408).run s = .ok (.BTYPE (16,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1863).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode4 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 424).run s = .ok (.C_LI (4,rr 5)) s := by
  change (encdec_compressed_backwards 0x4291).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode5 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 426).run s = .ok (.BTYPE (8,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode6 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 434).run s = .ok (.C_LI (5,rr 5)) s := by
  change (encdec_compressed_backwards 0x4295).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode7 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 436).run s = .ok (.BTYPE (8,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode8 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 444).run s = .ok (.C_LI (6,rr 5)) s := by
  change (encdec_compressed_backwards 0x4299).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode9 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 446).run s = .ok (.BTYPE (8,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode10 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 454).run s = .ok (.C_LI (8,rr 5)) s := by
  change (encdec_compressed_backwards 0x42a1).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode11 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 456).run s = .ok (.BTYPE (16,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1863).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode12 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 472).run s = .ok (.C_LI (9,rr 5)) s := by
  change (encdec_compressed_backwards 0x42a5).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode13 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 474).run s = .ok (.BTYPE (14,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1763).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode14 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 488).run s = .ok (.C_LI (10,rr 5)) s := by
  change (encdec_compressed_backwards 0x42a9).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode15 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 490).run s = .ok (.BTYPE (14,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1763).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode16 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 504).run s = .ok (.C_LI (11,rr 5)) s := by
  change (encdec_compressed_backwards 0x42ad).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode17 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 506).run s = .ok (.BTYPE (22,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x005b1b63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode18 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 528).run s = .ok (.C_LI (14,rr 5)) s := by
  change (encdec_compressed_backwards 0x42b9).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem limitOpDecode19 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 530).run s = .ok (.BTYPE (342,rr 5,rr 22,.BNE)) s := by
  change (encdec_backwards 0x145b1b63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
