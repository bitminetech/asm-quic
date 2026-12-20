import Proofs.QuicOnClientHelloField
import Proofs.QuicOnClientHelloRISCV64Enter

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.OnClientHello.Registered
private abbrev cr : BitVec 3 → cregidx := .Cregidx

def wordOffset : Field → Nat
  | .legacy => 50
  | .suites => 174
  | .suite => 244
  | .block => 408
  | .tag => 480
  | .length => 538
  | .version => 706
  | .groups => 776
  | .group => 844
  | .shares => 922
  | .shareGroup => 990
  | .shareLength => 1050

theorem prep0 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (wordOffset k + 0)).run s = .ok (.C_SDSP (17,rr 10)) s := by
  have raw : (decodeAt (wordOffset k + 0)).run s = (encdec_compressed_backwards 0xe52a).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep2 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (wordOffset k + 2)).run s = .ok (.LOAD (0,rr 10,rr 14,true,1)) s := by
  have raw : (decodeAt (wordOffset k + 2)).run s = (encdec_backwards 0x00054703).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep6 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (wordOffset k + 6)).run s = .ok (.STORE (112,rr 14,rr 2,1)) s := by
  have raw : (decodeAt (wordOffset k + 6)).run s = (encdec_backwards 0x06e10823).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep10 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (wordOffset k + 10)).run s = .ok (.LOAD (1,rr 10,rr 14,true,1)) s := by
  have raw : (decodeAt (wordOffset k + 10)).run s = (encdec_backwards 0x00154703).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep14 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (wordOffset k + 14)).run s = .ok (.STORE (113,rr 14,rr 2,1)) s := by
  have raw : (decodeAt (wordOffset k + 14)).run s = (encdec_backwards 0x06e108a3).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep18 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (wordOffset k + 18)).run s = .ok (.C_SDSP (15,rr 13)) s := by
  have raw : (decodeAt (wordOffset k + 18)).run s = (encdec_compressed_backwards 0xfcb6).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep20 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (wordOffset k + 20)).run s = .ok (.C_ADDI4SPN (cr 2,28)) s := by
  have raw : (decodeAt (wordOffset k + 20)).run s = (encdec_compressed_backwards 0x1888).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep22 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (wordOffset k + 22)).run s = .ok (.C_ADDI4SPN (cr 3,30)) s := by
  have raw : (decodeAt (wordOffset k + 22)).run s = (encdec_compressed_backwards 0x18ac).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem prep24 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (wordOffset k + 24)).run s = .ok (.C_ADDI4SPN (cr 4,32)) s := by
  have raw : (decodeAt (wordOffset k + 24)).run s = (encdec_compressed_backwards 0x0110).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.OnClientHello.RISCV64
