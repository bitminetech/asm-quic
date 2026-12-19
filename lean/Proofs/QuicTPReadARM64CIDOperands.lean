import Proofs.QuicTPReadARM64CIDArrival
import Expected.QuicCidIsARM64Baseline

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

theorem CIDArrived.operands (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    (Quic.CidIs.ARM64.count s).toNat = v.length ∧
    (Quic.CidIs.ARM64.extent s).toNat = (k.expected (peerContext a)).length ∧
    Quic.CidIs.reference s.mem.read8 (a.b.slot os.profile) (Quic.Equal.address a.b.connection k.offset)
      v.length (k.expected (peerContext a)).length =
        (0,if matchesID (k.expected (peerContext a)) v then 1 else 0) := by
  have g := e.geometry
  have byteView : ∀ x : Address, s.mem.read8 x = (bytes s.mem x.toNat).toBitVec := by
    intro x
    exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.ARM64.bytes_address s.mem x)).symm
  obtain ⟨size,limit,data⟩ := h.mem.identityRecord g e.valid (j := k) allowed byteView
  have fit : (Quic.Equal.address a.b.connection k.offset).toNat + 8 ≤ 2^64 := by
    have room : (Quic.Equal.address a.b.connection k.offset).toNat + 32 ≤ 2^64 :=
      subvalid g.record (g.cidRecord k)
    omega
  have fits : (k.expected (peerContext a)).length ≤ 20 := limit
  have inData : Stores s.mem.read8 (a.b.slot os.profile) v := h.data
  have n : s.readReg64 .x1 = cell os.profile a.b (countOffset os.profile) := h.sizePtr
  have recPtr : s.readReg64 .x2 = Quic.Equal.address a.b.connection k.offset := h.record
  refine ⟨?_,?_,cid_result inData data⟩
  · rw [Quic.CidIs.ARM64.count,n,read_word _ _ (subvalid g.scratch g.cidCount),h.count,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [Quic.CidIs.ARM64.extent,recPtr,read_word _ _ fit,size,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show (k.expected (peerContext a)).length < 2^64 by omega)

end Quic.TPRead.ARM64
