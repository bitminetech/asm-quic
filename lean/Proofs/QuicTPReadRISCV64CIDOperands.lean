import Proofs.QuicTPReadRISCV64CIDArrival
import Expected.QuicCidIsRISCV64Baseline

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
set_option maxHeartbeats 700000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

theorem CIDArrived.operands (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    (mappedBytes (mapping a s) (cell .linuxRV a.b (countOffset .linuxRV)) 8).toNat = v.length ∧
    (mappedBytes (mapping a s) (Quic.Equal.address a.b.connection k.offset) 8).toNat = (k.expected (peerContext a)).length ∧
    Quic.CidIs.reference (mappedRead a.physical s) (a.b.slot .linuxRV) (Quic.Equal.address a.b.connection k.offset)
      v.length (k.expected (peerContext a)).length =
        (0,if matchesID (k.expected (peerContext a)) v then 1 else 0) := by
  have g := e.geometry
  have byteView : ∀ x : Address, (mappedRead a.physical s) x = (bytes a s x.toNat).toBitVec := by
    intro x
    simp only [bytes,mappedBytesView,if_pos x.isLt,BitVec.ofNat_toNat]
    rfl
  obtain ⟨size,limit,data⟩ := h.mem.identityRecord g e.valid (j := k) allowed byteView
  have fit : (Quic.Equal.address a.b.connection k.offset).toNat + 8 ≤ 2^64 := by
    have room : (Quic.Equal.address a.b.connection k.offset).toNat + 32 ≤ 2^64 :=
      subvalid g.record (g.cidRecord k)
    omega
  have fits : (k.expected (peerContext a)).length ≤ 20 := limit
  have inData : Stores (mappedRead a.physical s) (a.b.slot .linuxRV) v := by
    intro i hi
    have data' := h.data i hi
    dsimp only at data'
    rw [readByte,← byteView] at data'
    exact data'
  refine ⟨?_,?_,cid_result inData data⟩
  · rw [mappedWord (a := a) (s := s) (subvalid g.scratch g.cidCount) rfl,h.count,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [mappedWord (a := a) (s := s) fit rfl,size,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show (k.expected (peerContext a)).length < 2^64 by omega)

end Quic.TPRead.RISCV64
