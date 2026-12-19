import Proofs.QuicTPReadRISCV64CopyCID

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

theorem prepOpSite0 (k : Identity) : prepareSite k + 0 ∈ rvSites := by cases k <;> decide +kernel

theorem prepOpDecode0 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (prepareSite k + 0)).run s = .ok (.C_ADDI4SPN (cr 2,28)) s := by
  have raw : (decodeAt (prepareSite k + 0)).run s = (encdec_compressed_backwards 0x1888).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem prepOpSite1 (k : Identity) : prepareSite k + 2 ∈ rvSites := by cases k <;> decide +kernel

theorem prepOpDecode1 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (prepareSite k + 2)).run s = .ok (.BTYPE (24,rr 0,rr 23,.BEQ)) s := by
  have raw : (decodeAt (prepareSite k + 2)).run s = (encdec_backwards 0x000b8c63).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem prepOpSite2 (k : Identity) : prepareSite k + 6 ∈ rvSites := by cases k <;> decide +kernel

theorem prepOpDecode2 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (prepareSite k + 6)).run s = .ok (.C_MV (rr 5,rr 19)) s := by
  have raw : (decodeAt (prepareSite k + 6)).run s = (encdec_compressed_backwards 0x82ce).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem prepOpSite3 (k : Identity) : prepareSite k + 8 ∈ rvSites := by cases k <;> decide +kernel

theorem prepOpDecode3 (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (prepareSite k + 8)).run s = .ok (.C_MV (rr 6,rr 10)) s := by
  have raw : (decodeAt (prepareSite k + 8)).run s = (encdec_compressed_backwards 0x832a).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
