import Proofs.QuicTPReadRISCV64Tag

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

theorem recoverSite0 (k : ReadKind) : readOffset k + 60 ∈ rvSites := by
  cases k <;> decide +kernel

theorem recoverWidth0 (k : ReadKind) : instructionWidth (readOffset k + 60) = 2 := by
  cases k <;> rfl

theorem recoverDecode0 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 60)).run s = .ok (.C_BNEZ (6,cr 2)) s := by
  have raw : (decodeAt (readOffset k + 60)).run s = (encdec_compressed_backwards 0xe511).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem recoverSite1 (k : ReadKind) : readOffset k + 62 ∈ rvSites := by
  cases k <;> decide +kernel

theorem recoverWidth1 (k : ReadKind) : instructionWidth (readOffset k + 62) = 2 := by
  cases k <;> rfl

theorem recoverDecode1 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 62)).run s = .ok (.C_LDSP (16,rr 12)) s := by
  have raw : (decodeAt (readOffset k + 62)).run s = (encdec_compressed_backwards 0x660a).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem recoverSite2 (k : ReadKind) : readOffset k + 64 ∈ rvSites := by
  cases k <;> decide +kernel

theorem recoverWidth2 (k : ReadKind) : instructionWidth (readOffset k + 64) = 2 := by
  cases k <;> rfl

theorem recoverDecode2 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 64)).run s = .ok (.C_LDSP (17,rr 11)) s := by
  have raw : (decodeAt (readOffset k + 64)).run s = (encdec_compressed_backwards 0x65aa).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem recoverSite3 (k : ReadKind) : readOffset k + 66 ∈ rvSites := by
  cases k <;> decide +kernel

theorem recoverWidth3 (k : ReadKind) : instructionWidth (readOffset k + 66) = 2 := by
  cases k <;> rfl

theorem recoverDecode3 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 66)).run s = .ok (.C_LDSP (18,rr 10)) s := by
  have raw : (decodeAt (readOffset k + 66)).run s = (encdec_compressed_backwards 0x654a).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem recoverSite4 (k : ReadKind) : readOffset k + 68 ∈ rvSites := by
  cases k <;> decide +kernel

theorem recoverWidth4 (k : ReadKind) : instructionWidth (readOffset k + 68) = 2 := by
  cases k <;> rfl

theorem recoverDecode4 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 68)).run s = .ok (.C_ADD (rr 10,rr 12)) s := by
  have raw : (decodeAt (readOffset k + 68)).run s = (encdec_compressed_backwards 0x9532).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem recoverSite5 (k : ReadKind) : readOffset k + 70 ∈ rvSites := by
  cases k <;> decide +kernel

theorem recoverWidth5 (k : ReadKind) : instructionWidth (readOffset k + 70) = 2 := by
  cases k <;> rfl

theorem recoverDecode5 (k : ReadKind) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (readOffset k + 70)).run s = .ok (.C_J 3) s := by
  have raw : (decodeAt (readOffset k + 70)).run s = (encdec_compressed_backwards 0xa019).run s := by
    cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
