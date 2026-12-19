import Proofs.QuicTPReadArguments
import Proofs.QuicTPReadRISCV64CopyWindow

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Sail.ConcurrencyInterfaceV1.PreSail

def readOffset : ReadKind → Nat
  | .tag => 74
  | .size => 158
  | .integer => 316

private abbrev rr : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem readSite0 (k : ReadKind) : readOffset k + 0 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth0 (k : ReadKind) : instructionWidth (readOffset k + 0) = 4 := by
  cases k <;> rfl

theorem readDecode0 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (readOffset k + 0)).run s = .ok (.BTYPE (72,rr 11,rr 10,.BGEU)) s := by
  have raw : (decodeAt (readOffset k + 0)).run s = (encdec_backwards 0x04b57463).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite1 (k : ReadKind) : readOffset k + 4 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth1 (k : ReadKind) : instructionWidth (readOffset k + 4) = 2 := by
  cases k <;> rfl

theorem readDecode1 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 4)).run s = .ok (.C_SDSP (18,rr 10)) s := by
  have raw : (decodeAt (readOffset k + 4)).run s = (encdec_compressed_backwards 0xe92a).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite2 (k : ReadKind) : readOffset k + 6 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth2 (k : ReadKind) : instructionWidth (readOffset k + 6) = 4 := by
  cases k <;> rfl

theorem readDecode2 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (readOffset k + 6)).run s = .ok (.RTYPE (rr 10,rr 11,rr 13,.SUB)) s := by
  have raw : (decodeAt (readOffset k + 6)).run s = (encdec_backwards 0x40a586b3).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite3 (k : ReadKind) : readOffset k + 10 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth3 (k : ReadKind) : instructionWidth (readOffset k + 10) = 2 := by
  cases k <;> rfl

theorem readDecode3 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 10)).run s = .ok (.C_LI (8,rr 14)) s := by
  have raw : (decodeAt (readOffset k + 10)).run s = (encdec_compressed_backwards 0x4721).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite4 (k : ReadKind) : readOffset k + 12 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth4 (k : ReadKind) : instructionWidth (readOffset k + 12) = 4 := by
  cases k <;> rfl

theorem readDecode4 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (readOffset k + 12)).run s = .ok (.BTYPE (6,rr 13,rr 14,.BGEU)) s := by
  have raw : (decodeAt (readOffset k + 12)).run s = (encdec_backwards 0x00d77363).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite5 (k : ReadKind) : readOffset k + 16 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth5 (k : ReadKind) : instructionWidth (readOffset k + 16) = 2 := by
  cases k <;> rfl

theorem readDecode5 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 16)).run s = .ok (.C_MV (rr 13,rr 14)) s := by
  have raw : (decodeAt (readOffset k + 16)).run s = (encdec_compressed_backwards 0x86ba).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite6 (k : ReadKind) : readOffset k + 18 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth6 (k : ReadKind) : instructionWidth (readOffset k + 18) = 2 := by
  cases k <;> rfl

theorem readDecode6 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 18)).run s = .ok (.C_SDSP (15,rr 13)) s := by
  have raw : (decodeAt (readOffset k + 18)).run s = (encdec_compressed_backwards 0xfcb6).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite7 (k : ReadKind) : readOffset k + 20 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth7 (k : ReadKind) : instructionWidth (readOffset k + 20) = 2 := by
  cases k <;> rfl

theorem readDecode7 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 20)).run s = .ok (.C_ADDI4SPN (cr 6,28)) s := by
  have raw : (decodeAt (readOffset k + 20)).run s = (encdec_compressed_backwards 0x1898).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite8 (k : ReadKind) : readOffset k + 22 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth8 (k : ReadKind) : instructionWidth (readOffset k + 22) = 2 := by
  cases k <;> rfl

theorem readDecode8 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 22)).run s = .ok (.C_LI (0,rr 15)) s := by
  have raw : (decodeAt (readOffset k + 22)).run s = (encdec_compressed_backwards 0x4781).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite9 (k : ReadKind) : readOffset k + 46 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth9 (k : ReadKind) : instructionWidth (readOffset k + 46) = 2 := by
  cases k <;> rfl

theorem readDecode9 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 46)).run s = .ok (.C_MV (rr 10,rr 14)) s := by
  have raw : (decodeAt (readOffset k + 46)).run s = (encdec_compressed_backwards 0x853a).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite10 (k : ReadKind) : readOffset k + 48 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth10 (k : ReadKind) : instructionWidth (readOffset k + 48) = 4 := by
  cases k <;> rfl

theorem readDecode10 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (readOffset k + 48)).run s = .ok (.ITYPE (8,rr 14,rr 11,.ADDI)) s := by
  have raw : (decodeAt (readOffset k + 48)).run s = (encdec_backwards 0x00870593).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem readSite11 (k : ReadKind) : readOffset k + 52 ∈ rvSites := by
  cases k <;> decide +kernel

theorem readWidth11 (k : ReadKind) : instructionWidth (readOffset k + 52) = 4 := by
  cases k <;> rfl

theorem readDecode11 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (readOffset k + 52)).run s = .ok (.ITYPE (16,rr 14,rr 12,.ADDI)) s := by
  have raw : (decodeAt (readOffset k + 52)).run s = (encdec_backwards 0x01070613).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
