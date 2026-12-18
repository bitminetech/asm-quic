import Proofs.QuicCertExtsRows
import Proofs.QuicCertExtsX86Validate

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



theorem readCell (e : Loaded load a) {v : Address} {idx value : Nat}
    (cell : RowCell os.profile a.b v idx) (val : readLE (bytes s.mem) idx 2 = value) :
    Value.trunc .w (s.mem.readSize .w v) = BitVec.ofNat 64 value := by
  have room := subvalid e.geometry.stack cell.stack
  rw [← cell.offset] at val
  have h := Quic.HeapFree.X86_64.readN_le s.mem v 2 (by decide) room
  have le : readLE (bytes s.mem) v.toNat 2 = (s.mem.readSize .w v).toNat := h.1
  rw [le] at val
  rw [←val,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have bound : (s.mem.readSize .w v).toNat < 2^16 := h.2
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc,Size.mask,BitVec.toNat_and]
  change (s.mem.readSize .w v).toNat &&& (2^16-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt bound]

end Quic.CertExts.X86_64
