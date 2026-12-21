import Proofs.QuicPacketBuildReserve
import Proofs.QuicPacketBuildFour

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFrame.Registered (Placed)
open Quic.StreamRead (address)

def pnByte (v : Address) (i : Nat) : UInt8 := UInt8.ofBitVec ((v >>> i).setWidth 8)

def pnBytes (b : Buffers) :=
  [pnByte b.number.toBitVec 24,pnByte b.number.toBitVec 16,
   pnByte b.number.toBitVec 8,pnByte b.number.toBitVec 0]

theorem pnBytes_eq (b : Buffers) :
    pnBytes b = (EthLib.Base.ByteOrder.toBE 4 b.number.toNat).toList := by
  have take (v : Address) (i : Nat) :
      pnByte v i = UInt8.ofNat (v.toNat / 2^i) := by
    apply UInt8.toNat_inj.mp
    simp [pnByte,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  simp only [pnBytes,take,EthLib.Base.ByteOrder.toBE,EthLib.Base.ByteOrder.toBE.go,
    Vector.toList_mk,Nat.div_div_eq_div_mul,Nat.pow_zero,Nat.div_one]
  rfl

def sizeWithPN (xs : List UInt8) (gap : Nat) := xs.length+gap+4

theorem pnEnd (b : Buffers) (xs : List UInt8) (gap : Nat) :
    b.atByte (xs.length+gap) + 4 = b.atByte (sizeWithPN xs gap) :=
  atByte_add b _ 4

theorem headerOffset (b : Buffers) (n : Nat) :
    b.atByte n - b.cursor = BitVec.ofNat 64 n := by
  change b.cursor + _ - b.cursor = _
  rw [BitVec.add_comm,BitVec.add_sub_cancel]

variable {b : Buffers} {p : Profile} {m t u : Bytes}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap : Nat}

theorem Leading.number (h : Leading p b m t slots xs gap) (g : Geometry p b) :
    wordAt t (b.packet+24) = b.number.toBitVec := by
  obtain ⟨v,hv,bank⟩ := h.written
  have at0 : b.atByte 0 = b.cursor := by simp [Buffers.atByte]
  rw [← at0] at hv
  have hit := g.packetWord (i := 24) (by decide)
  have fit := h.fit
  have eq : wordAt t (b.packet+24) = wordAt (withLength b m xs.length gap) (b.packet+24) := by
    apply sameWord g.record hit
    intro x hx
    rw [bank.record g hx,g.outsideWire (by omega) hv x (g.recordWire x hx)]
  rw [eq,withLength]
  split
  · exact wordWritten _ _ _
  · rw [wordPreserved]
    · exact wordWritten _ _ _
    right
    have small : (b.packet+24).toNat = b.packet.toNat+24 :=
      offset_nat g.record (d := 24) (w := 8) (by change _ ≤ 160;decide) (by decide)
    have big : (b.packet+56).toNat = b.packet.toNat+56 :=
      offset_nat g.record (d := 56) (w := 8) (by change _ ≤ 160;decide) (by decide)
    omega

structure HeaderWritten (p : Profile) (b : Buffers) (m t : Bytes) (slots : List (Nat × Address))
    (xs : List UInt8) (gap : Nat) : Prop where
  fit : b.start + sizeWithPN xs gap ≤ 1184
  data : ∃ v w, Placed (withLength b m xs.length gap) v b.cursor xs ∧
    Placed v w (b.atByte (xs.length+gap)) (pnBytes b) ∧
    Installed p b (written w (b.packet+8) (BitVec.ofNat 64 (sizeWithPN xs gap))) t slots

theorem Leading.finish (h : Leading p b m t slots xs gap) (g : Geometry p b) {z : Bytes}
    (pn : Placed t u (b.atByte (xs.length+gap)) (pnBytes b))
    (save : z = Quic.StreamFree.Registered.written u (b.packet+8) (BitVec.ofNat 64 (sizeWithPN xs gap))) :
    HeaderWritten p b m z slots xs gap := by
  obtain ⟨v,hv,bank⟩ := h.written
  have fit := h.fit
  obtain ⟨w,hw,after⟩ := bank.placed g (by change b.start + (xs.length+gap) + 4 ≤ 1184;exact fit) pn
  exact ⟨by unfold sizeWithPN;omega,v,w,hv,hw,after.packetStore g (g.packetWord (i := 8) (by decide)) save⟩

end Quic.PacketBuild.Registered
