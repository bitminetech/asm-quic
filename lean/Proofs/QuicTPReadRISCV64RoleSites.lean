import Proofs.QuicTPReadRISCV64Numeric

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

theorem roleOpDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 544).run s = .ok (.LOAD (16,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0104b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem roleOpDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 548).run s = .ok (.BTYPE (506,rr 0,rr 5,.BNE)) s := by
  change (encdec_backwards 0x1e029d63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem roleOpDecode2 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 616).run s = .ok (.LOAD (16,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0104b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem roleOpDecode3 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 620).run s = .ok (.BTYPE (434,rr 0,rr 5,.BNE)) s := by
  change (encdec_backwards 0x1a029963).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem roleOpDecode4 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 788).run s = .ok (.LOAD (16,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0104b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem roleOpDecode5 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 792).run s = .ok (.BTYPE (262,rr 0,rr 5,.BNE)) s := by
  change (encdec_backwards 0x10029363).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
