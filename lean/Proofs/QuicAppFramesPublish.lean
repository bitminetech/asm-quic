import Proofs.QuicAppFramesMarked

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt wordWritten submem subvalid)
open Quic.StreamFrame.Registered (address_add)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {count : UInt64} {c : Control}
    {s : State} {d : Nat}

def PacketView (b : Buffers) (m : Bytes) (packet : StreamOut.Packet) :=
  ∀ i < 160, packetAt b (byteView m) i = packet i

structure Published (b : Buffers) (s : State) (c : Control) (m u : Bytes) : Prop where
  packet : PacketView b u (c.packet b.q s)
  frame : RecordOnly b m u
  flags : wordAt u (b.packet+40) = (c.gate s).packetFlags.toBitVec
  count : wordAt u (b.packet+48) = (c.gate s).referenceCount.toBitVec

theorem packetWord (g : Geometry p b) (fit : d+8 ≤ 160) (w : Address)
    (data : ∀ j < 8, packetAt b (byteView m) (d+j) = AddRef.littleEndianByte w j) :
    wordAt m (address b.packet d) = w := by
  let v := address b.packet d
  refine Eq.trans ?_ (wordWritten m v w)
  have pos : v.toNat = b.packet.toNat+d := offset_nat g.record fit (by decide)
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro j hj
  have a : (address b.packet (d+j)).toNat = v.toNat+j := by
    rw [pos,Nat.add_assoc]
    exact offset_nat g.record (d := d+j) (w := 1) (by change d+j+1 ≤ 160;omega) (by decide)
  have h := congrArg UInt8.ofBitVec (data j hj)
  unfold packetAt byteView at h
  rw [a] at h
  change m (v.toNat+j) = _
  rw [show m (v.toNat+j) = _ from h]
  simp only [Quic.StreamFree.Registered.written,HeapAlloc.Write.apply,
    if_pos (show v.toNat ≤ v.toNat+j ∧ v.toNat+j < v.toNat+8 by omega),Nat.add_sub_cancel_left]
  apply UInt8.toNat_inj.mp
  simp [AddRef.littleEndianByte,EthLib.Base.ByteOrder.toLE,Vector.getD,hj,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem Appended.flags (write : Appended b c count m t) (g : Geometry p b) :
    wordAt t (b.packet+40) = wordAt m (b.packet+40) := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have eq := write (40+i) (by omega)
  rw [AddRef.append,if_neg (by unfold AddRef.countOffset;omega),
    if_neg (by unfold AddRef.slotOffset AddRef.refsOffset AddRef.refSize;omega)] at eq
  have pos : (b.packet+40).toNat = b.packet.toNat+40 :=
    offset_nat g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)
  have a : (address b.packet (40+i)).toNat = b.packet.toNat+(40+i) :=
    offset_nat g.record (d := 40+i) (w := 1) (by change 40+i+1 ≤ 160;omega) (by decide)
  unfold packetAt byteView at eq
  rw [a,← Nat.add_assoc,← pos] at eq
  exact congrArg UInt8.ofBitVec eq

theorem publishPacket (write : if c = .response then t = m else Appended b c s.gate.referenceCount m t)
    (used : wordAt m (b.packet+48) = s.gate.referenceCount.toBitVec)
    (g : Geometry p b) (packet : PacketView b m s.packet)
    (frame : RecordOnly b m t) (mark : Marked b s.gate.packetFlags t u)
    (flags : wordAt u (b.packet+40) = Elicit.mark s.gate.packetFlags.toBitVec) :
    Published b s c m u := by
  have pos : (b.packet+40).toNat = b.packet.toNat+40 :=
    offset_nat g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)
  have other (i : Nat) (hi : i < 160) (miss : ¬ (40 ≤ i ∧ i < 48)) :
      packetAt b (byteView u) i = packetAt b (byteView t) i := by
    have loc : (address b.packet i).toNat = b.packet.toNat+i :=
      offset_nat g.record (d := i) (w := 1) hi (by decide)
    refine congrArg UInt8.toBitVec (mark.other _ ?_)
    simp only [Region.Contains,pos,loc];omega
  refine ⟨?_,fun v hv => (mark.recordOnly v hv).trans (frame v hv),by cases c <;> exact flags,?_⟩
  · intro i hi
    unfold Control.packet
    split
    next hit =>
      have addr : address (b.packet+40) (i-40) = address b.packet i := by
        change address (address b.packet 40) _ = _
        rw [address_add,Nat.add_sub_of_le hit.1]
      rw [packetAt,← addr]
      exact mark.flagsWord _ (by omega)
    next miss =>
      rw [other i hi miss]
      by_cases resp : c = .response
      · rw [if_pos resp] at write ⊢
        rw [write];exact packet _ hi
      · rw [if_neg resp] at write ⊢
        rw [write i hi]
        unfold AddRef.append
        rw [packet i hi]
  · by_cases resp : c = .response
    · rw [if_pos resp] at write
      subst t
      rw [Control.gate,if_pos resp]
      refine (sameWord (subvalid g.record g.usedRange) (includes (Nat.le_refl 8)) ?_).trans used
      intro v hv
      have count : (b.packet+48).toNat = b.packet.toNat+48 :=
        offset_nat g.record (d := 48) (w := 8) (by change 48+8 ≤ 160;decide) (by decide)
      apply mark.other
      simp only [Region.Contains,pos,count] at hv ⊢
      omega
    rw [if_neg resp] at write
    rw [Control.gate,if_neg resp]
    apply packetWord g (d := 48) (by decide)
    intro j hj
    rw [other _ (by omega) (by omega),write _ (by omega),AddRef.append,
      if_pos (by unfold AddRef.countOffset;omega)]
    rw [show 48+j-AddRef.countOffset = j by unfold AddRef.countOffset;omega]
    have inc : BitVec.ofNat 64 (s.gate.referenceCount.toNat + 1) =
        (StreamOut.nextGate s.gate).referenceCount.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [StreamOut.nextGate,UInt64.toNat_add]
    rw [inc]

end Quic.AppFrames.Registered
