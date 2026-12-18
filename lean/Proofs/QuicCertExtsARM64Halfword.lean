import Proofs.QuicCertExtsRows
import Proofs.QuicCertExtsARM64Validate

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


theorem bytes_address (m : Memory) (v : Address) :
    bytes m v.toNat = UInt8.ofBitVec (m.read8 v) := by
  simp [bytes,Quic.HeapFree.ARM64.bytes,v.isLt]

theorem le16 (m : Memory) (v : Address) (fit : v.toNat + 2 ≤ 2^64) :
    (m.read16 v).toNat = readLE (bytes m) v.toNat 2 := by
  have next : (v + 1#64).toNat = v.toNat + 1 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [StreamDropRx.readLE_succ _ _ 1,StreamDropRx.readLE_succ _ _ 0]
  rw [show readLE (bytes m) (v.toNat+1+1) 0 = 0 by rfl,← next,bytes_address,bytes_address]
  simp only [Memory.read16,UInt8.toNat,BitVec.toNat_append,BitVec.add_zero]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (m.read8 v).isLt, Nat.shiftLeft_eq]
  omega


theorem readCell (e : Loaded load a) {v : Address} {idx value : Nat}
    (cell : RowCell os.profile a.b v idx) (val : readLE (bytes s.mem) idx 2 = value) :
    (s.mem.read16 v).setWidth 64 = BitVec.ofNat 64 value := by
  have room := subvalid e.geometry.stack cell.stack
  rw [← cell.offset] at val
  rw [←le16 s.mem v room] at val
  rw [←val,BitVec.ofNat_toNat]

end Quic.CertExts.ARM64
