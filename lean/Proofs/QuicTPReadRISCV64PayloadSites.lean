import Proofs.QuicTPReadRISCV64FirstField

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

theorem payloadOpDecode0 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 248).run s = .ok (.C_MV (rr 19,rr 10)) s := by
  change (encdec_compressed_backwards 0x89aa).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem payloadOpDecode1 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 250).run s = .ok (.RTYPE (rr 23,rr 19,rr 24,.ADD)) s := by
  change (encdec_backwards 0x01798c33).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem payloadOpDecode2 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 254).run s = .ok (.C_LI (16,rr 5)) s := by
  change (encdec_compressed_backwards 0x42c1).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem payloadOpDecode3 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 256).run s = .ok (.BTYPE (616,rr 22,rr 5,.BLTU)) s := by
  change (encdec_backwards 0x2762e463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem payloadOpDecode4 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 872).run s = .ok (.C_MV (rr 19,rr 24)) s := by
  change (encdec_compressed_backwards 0x89e2).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

theorem payloadOpDecode5 (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 874).run s = .ok (.C_J (-404)) s := by
  change (encdec_compressed_backwards 0xb9e1).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,↓run_map,decodedReg,enabled,↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
