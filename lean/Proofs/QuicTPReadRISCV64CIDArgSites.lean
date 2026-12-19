import Proofs.QuicTPReadRISCV64CIDInvoke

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

theorem argOpSite0 (k : Identity) : passSite k + 0 ∈ rvSites := by cases k <;> decide +kernel

theorem argOpDecode0 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (passSite k + 0)).run s = .ok (.C_LI (0,rr 7)) s := by
  have raw : (decodeAt (passSite k + 0)).run s = (encdec_compressed_backwards 0x4381).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem argOpSite1 (k : Identity) : passSite k + 2 ∈ rvSites := by cases k <;> decide +kernel

theorem argOpDecode1 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (passSite k + 2)).run s = .ok (.C_SDSP (20,rr 23)) s := by
  have raw : (decodeAt (passSite k + 2)).run s = (encdec_compressed_backwards 0xf15e).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem argOpSite2 (k : Identity) : passSite k + 4 ∈ rvSites := by cases k <;> decide +kernel

theorem argOpDecode2 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (passSite k + 4)).run s = .ok (.C_ADDI4SPN (cr 3,40)) s := by
  have raw : (decodeAt (passSite k + 4)).run s = (encdec_compressed_backwards 0x110c).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem argOpSite3 (k : Identity) : passSite k + 6 ∈ rvSites := by cases k <;> decide +kernel

theorem argOpDecode3 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (passSite k + 6)).run s = .ok (.ITYPE (BitVec.ofNat 12 k.offset,rr 9,rr 12,.ADDI)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  cases k
  · change (encdec_backwards 0x0e848613).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x10848613).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x12848613).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
    all_goals rfl

theorem argOpSite4 (k : Identity) : passSite k + 10 ∈ rvSites := by cases k <;> decide +kernel

theorem argOpDecode4 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (passSite k + 10)).run s = .ok (.C_ADDI4SPN (cr 5,42)) s := by
  have raw : (decodeAt (passSite k + 10)).run s = (encdec_compressed_backwards 0x1134).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
