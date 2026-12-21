import Proofs.QuicFramesOutMarked
import Proofs.QuicFramesOutExtend
import Proofs.QuicFramesOutCryptoMin

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.StreamFree.Registered (wordWritten)
open Quic.StreamFrame.Registered (address_add)
variable {count : UInt64} {c : Address} {d : Nat}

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
  unfold packetAt byteView Quic.AppFrames.Registered.byteView at h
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
  unfold packetAt byteView Quic.AppFrames.Registered.byteView at eq
  rw [a,← Nat.add_assoc,← pos] at eq
  exact congrArg UInt8.ofBitVec eq

def packetStep (q : State) (gate : MayElicit.Input) (packet : StreamOut.Packet) :=
  {q with app := {q.app with gate := gate,packet := packet}}

theorem DataView.packetStep (h : DataView p b orig m q) (g : Geometry p b)
    {gate : MayElicit.Input} {packet : StreamOut.Packet}
    (cap : gate.referenceCount.toNat ≤ AddRef.capacity)
    (space : gate.spaceFlags = q.app.gate.spaceFlags)
    (frame : RecordOnly b m t) (data : PacketView b t packet)
    (flags : wordAt t (b.packet+40) = gate.packetFlags.toBitVec)
    (used : wordAt t (b.packet+48) = gate.referenceCount.toBitVec) :
    DataView p b orig t (Registered.packetStep q gate packet) := by
  have state {v : Address} (hit : inside b.state v 8) : wordAt t v = wordAt m v :=
    sameWord g.state hit (fun v live => frame v (fun hv => g.recordState v hv live))
  have sp : inside b.state b.sprec 8 := by simpa using g.spaceRead (i := 0) (by decide)
  refine ⟨⟨h.room,cap,h.within.sent,h.within.credit,h.within.monotone,h.within.available⟩,
    fun v clean => (frame v clean.2.1).trans (h.keep v clean),
    (state sp).trans (h.spaceFlags.trans (congrArg UInt64.toBitVec space.symm)),
    (state (g.spaceRead (i := 40) (by decide))).trans h.ackCount,
    (state (g.spaceRead (i := 48) (by decide))).trans h.ackAt,
    (state (g.spaceRead (i := 384) (by decide))).trans h.cryptoSent,
    (state (g.connectionRead (i := 72) (by decide))).trans h.flags,
    (state (g.connectionRead (i := 224) (by decide))).trans h.retirement,
    (congrArg BitVec.toNat (state (g.connectionRead (i := 2120) (by decide)))).trans h.charged,
    ?_,data,flags,used,?_,?_,?_⟩
  · intro i delta eq
    obtain ⟨⟨x,hx,rfl⟩,image⟩ := h.changed i delta eq
    exact ⟨⟨x,hx,rfl⟩,SlotWords.updated (fun _ fit => state (g.streamRead hx fit)) image⟩
  · intro i hi
    have hit : i < q.app.wire.length := hi
    exact (frame _ (fun hv => g.recordWire _ hv (g.atByteHit (by have := h.room;omega)))).trans (h.wire i hit)
  · intro i hi
    have hit : b.wire.Contains (address b.output i) :=
      regionByte g.wire (show i < 1184 from Nat.lt_of_lt_of_le hi g.start)
    exact (frame _ (fun hv => g.recordWire _ hv hit)).trans (h.leading i hi)
  · intro none x hx d fit
    exact (state (g.streamRead hx fit)).trans (h.unvisited none x hx d fit)

def recorded (q : State) (c : Address) :=
  packetStep q {q.app.gate with referenceCount := q.app.gate.referenceCount+1}
    (AddRef.append q.app.packet q.app.gate.referenceCount.toNat (recovery c))

theorem DataView.recorded (h : DataView p b orig m q) (g : Geometry p b)
    (ok : cryptoAllowed q = true)
    (write : Appended b c q.app.gate.referenceCount m t) (frame : RecordOnly b m t) :
    DataView p b orig t (Registered.recorded q c) := by
  refine h.packetStep g (StreamOut.gateStep (g := q.app.gate) ok).2 rfl frame ?_
    ((write.flags g).trans h.packetFlags) ?_
  · intro i hi
    rw [write i hi]
    unfold AddRef.append
    rw [h.packet i hi]
  · apply packetWord g (d := 48) (by decide)
    intro j hj
    rw [write _ (by omega),AddRef.append,if_pos (by unfold AddRef.countOffset;omega)]
    rw [show 48+j-AddRef.countOffset = j by unfold AddRef.countOffset;omega]
    have inc : BitVec.ofNat 64 (q.app.gate.referenceCount.toNat + 1) =
        (q.app.gate.referenceCount+1).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [UInt64.toNat_add]
    rw [inc]

def elicited (q : State) :=
  packetStep q {q.app.gate with packetFlags := UInt64.ofBitVec (Elicit.mark q.app.gate.packetFlags.toBitVec)}
    (marked q.app.gate q.app.packet)

theorem DataView.elicited (h : DataView p b orig m q) (g : Geometry p b)
    (mark : Marked b q.app.gate.packetFlags m t)
    (flags : wordAt t (b.packet+40) = Elicit.mark q.app.gate.packetFlags.toBitVec) :
    DataView p b orig t (Registered.elicited q) := by
  have pos : (b.packet+40).toNat = b.packet.toNat+40 :=
    offset_nat g.record (d := 40) (w := 8) (by change 40+8 ≤ 160;decide) (by decide)
  refine h.packetStep g h.within.count rfl mark.recordOnly ?_ flags ?_
  · intro i hi
    unfold marked
    split
    next hit =>
      have addr : address (b.packet+40) (i-40) = address b.packet i := by
        change address (address b.packet 40) _ = _
        rw [address_add,Nat.add_sub_of_le hit.1]
      rw [packetAt,← addr]
      exact mark.flagsWord _ (by omega)
    next miss =>
      have loc : (address b.packet i).toNat = b.packet.toNat+i :=
        offset_nat g.record (d := i) (w := 1) hi (by decide)
      refine Eq.trans ?_ (h.packet _ hi)
      refine congrArg UInt8.toBitVec (mark.other _ ?_)
      simp only [Region.Contains,pos,loc];omega
  · refine (sameWord (subvalid g.record g.usedRange) (includes (Nat.le_refl 8)) ?_).trans h.used
    intro v hv
    have count : (b.packet+48).toNat = b.packet.toNat+48 :=
      offset_nat g.record (d := 48) (w := 8) (by change 48+8 ≤ 160;decide) (by decide)
    apply mark.other
    simp only [Region.Contains,pos,count] at hv ⊢
    omega

end Quic.FramesOut.Registered
