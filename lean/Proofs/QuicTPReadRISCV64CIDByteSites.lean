import Proofs.QuicTPReadRISCV64GuardField
import Proofs.QuicTPReadStagedID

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

def cidByteOffset : Identity → Nat
  | .original => 568
  | .initial => 740
  | .retry => 828

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem cidByteSite0 (k : Identity) : cidByteOffset k + 0 ∈ rvSites := by
  cases k <;> decide +kernel

theorem cidByteDecode0 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (cidByteOffset k + 0)).run s = .ok (.LOAD (0, rr 5, rr 7, true, 1)) s := by
  have raw : (decodeAt (cidByteOffset k + 0)).run s = (encdec_backwards 0x0002c383).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem cidByteSite1 (k : Identity) : cidByteOffset k + 4 ∈ rvSites := by
  cases k <;> decide +kernel

theorem cidByteDecode1 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (cidByteOffset k + 4)).run s = .ok (.STORE (0, rr 7, rr 6, 1)) s := by
  have raw : (decodeAt (cidByteOffset k + 4)).run s = (encdec_backwards 0x00730023).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem cidByteSite2 (k : Identity) : cidByteOffset k + 8 ∈ rvSites := by
  cases k <;> decide +kernel

theorem cidByteDecode2 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cidByteOffset k + 8)).run s = .ok (.C_ADDI (1, rr 5)) s := by
  have raw : (decodeAt (cidByteOffset k + 8)).run s = (encdec_compressed_backwards 0x0285).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem cidByteSite3 (k : Identity) : cidByteOffset k + 10 ∈ rvSites := by
  cases k <;> decide +kernel

theorem cidByteDecode3 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cidByteOffset k + 10)).run s = .ok (.C_ADDI (1, rr 6)) s := by
  have raw : (decodeAt (cidByteOffset k + 10)).run s = (encdec_compressed_backwards 0x0305).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem cidByteSite4 (k : Identity) : cidByteOffset k + 12 ∈ rvSites := by
  cases k <;> decide +kernel

theorem cidByteDecode4 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (cidByteOffset k + 12)).run s = .ok (.BTYPE (-12, rr 24, rr 5, .BNE)) s := by
  have raw : (decodeAt (cidByteOffset k + 12)).run s = (encdec_backwards 0xff829ae3).run s := by
    cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
