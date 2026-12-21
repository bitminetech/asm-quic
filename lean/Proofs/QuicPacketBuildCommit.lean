import Proofs.QuicPacketBuildFrameData
import Proofs.QuicPacketBuildFramePrefix

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem subvalid)
open Quic.StreamRead (address)
open Quic.AppFrames.Registered (Slot SlotWords Views)

variable {p : Profile} {b : Buffers} {m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap n : Nat}
    {r : Address} {targets : FrameTargets} {header payload : Nat → Prop}

open Quic.AppFrames.Registered (byteView)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot)
variable {u orig : Bytes} {head : Header} {res : Result}

def counted (b : Buffers) (t : Bytes) (n : Nat) :=
  written t (b.packet+16) (BitVec.ofNat 64 n)

def committed (b : Buffers) (t : Bytes) (n : Nat) :=
  if n = 0 then t else written (counted b t n) (b.sprec+8) (b.number.toBitVec+1)

theorem numberAway (g : Geometry p b) (v : Address) (out : ¬ b.state.Contains v)
    (m : Bytes) (w : Address) : written m (b.sprec+8) w v.toNat = m v.toNat := by
  have miss : ¬ ((b.sprec+8).toNat ≤ v.toNat ∧ v.toNat < (b.sprec+8).toNat+8) :=
    fun hit => out (submem (g.spaceRead (i := 8) (by decide)) hit)
  simp only [written,Quic.HeapAlloc.Write.apply,miss,if_false]

theorem committedWire (g : Geometry p b) (m : Bytes) (n : Nat) {v : Address} (hit : b.wire.Contains v) :
    committed b m n v.toNat = m v.toNat := by
  unfold committed
  split
  · rfl
  rw [numberAway g v (fun here => g.stateWire v here hit)]
  exact outsideStore (g.packetWord (i := 16) (by decide)) (fun here => g.recordWire v here hit)

theorem committedWord (g : Geometry p b) (m : Bytes) (n : Nat)
    {v : Address} (hit : inside b.state v 8)
    (sep : (b.sprec+8).toNat+8 ≤ v.toNat ∨ v.toNat+8 ≤ (b.sprec+8).toNat) :
    wordAt (committed b m n) v = wordAt m v := by
  unfold committed
  split
  · rfl
  rw [wordPreserved _ _ _ _ sep]
  apply sameWord g.state hit
  intro x hx
  exact outsideStore (g.packetWord (i := 16) (by decide))
    ((List.pairwise_cons.mp g.apart).1 _ (by simp) x hx)

theorem spaceNat (g : Geometry p b) (d : Nat) (fit : d+8 ≤ 496) :
    (b.sprec+BitVec.ofNat 64 d).toNat = b.connection.toNat+(344+496*b.space)+d := by
  have off : b.sprec.toNat = b.connection.toNat+(344+496*b.space) :=
    offset_nat (subvalid g.state g.connRange) (d := 344+496*b.space) (w := 496)
      (by have := g.space;change _ ≤ 2520;omega) (by decide)
  rw [← off]
  exact offset_nat (subvalid g.state g.spaceRange) fit (by decide)

theorem committedSpace (g : Geometry p b) (m : Bytes) (n d : Nat)
    (fit : d+8 ≤ 496) (apart : d = 0 ∨ 16 ≤ d) :
    wordAt (committed b m n) (b.sprec+BitVec.ofNat 64 d) = wordAt m (b.sprec+BitVec.ofNat 64 d) := by
  apply committedWord g m n (g.spaceRead fit)
  erw [spaceNat g d fit,spaceNat g 8 (by decide)]
  omega

theorem committedConn (g : Geometry p b) (m : Bytes) (n d : Nat)
    (fit : d+8 ≤ 2520) (apart : d+8 ≤ 344 ∨ 2112 ≤ d) :
    wordAt (committed b m n) (b.connection+BitVec.ofNat 64 d) =
      wordAt m (b.connection+BitVec.ofNat 64 d) := by
  apply committedWord g m n (g.connectionRead fit)
  have pos : (b.connection+BitVec.ofNat 64 d).toNat = b.connection.toNat+d :=
    offset_nat (subvalid g.state g.connRange) fit (by decide)
  have := g.space
  erw [pos,spaceNat g 8 (by decide)]
  omega

theorem committedStream (g : Geometry p b) (m : Bytes) (n : Nat) {x : Slot} (hx : x ∈ b.slots) :
    SlotWords (b.stream x.index) (wordAt m) (wordAt (committed b m n)) := by
  intro d fit
  apply committedWord g m n (g.streamRead hx fit)
  have pos : (b.stream x.index + BitVec.ofNat 64 d).toNat = (b.stream x.index).toNat+d :=
    offset_nat (subvalid g.state (g.streamRange hx)) fit (by decide)
  have := g.conn
  have := g.space
  erw [pos,g.streamNat hx,spaceNat g 8 (by decide),g.connection_nat,Buffers.streamOffset]
  omega

def payloadSize (b : Buffers) (m : Bytes) := (answer b m).frames.app.wire.length

theorem FrameData.committedNumber (h : FrameData b m t (answer b m)) :
    wordAt (committed b t (payloadSize b m)) (b.sprec+8) = (answer b m).nextNumber.toBitVec := by
  have eq : (answer b m).nextNumber =
      if (answer b m).frames.app.wire.isEmpty then b.number else b.number+1 := rfl
  rw [eq,committed,payloadSize]
  cases (answer b m).frames.app.wire with
  | nil => exact h.number
  | cons x xs => exact wordWritten _ _ _

theorem FrameData.committedPacket (h : FrameData b m t (answer b m)) (g : Geometry p b)
    (i : Nat) (hi : i < 160) :
    packetAt b (byteView (committed b t (payloadSize b m))) i = (answer b m).record i := by
  have hit : b.record.Contains (address b.packet i) := regionByte g.record hi
  have out : ¬ b.state.Contains (address b.packet i) :=
    fun live => (List.pairwise_cons.mp g.apart).1 _ (by simp) _ live hit
  rw [committed,Result.record]
  split
  · next zero =>
    rw [h.packet i hi]
    split
    · next bounds =>
      have pos : (answer b m).frames.app.wire.length = 0 := zero
      rw [pos,zeroByte]
      exact payloadSlot (readRequest b m) (initial b) bounds.1 bounds.2
    · rfl
  · refine (congrArg UInt8.toBitVec (numberAway g _ out _ _)).trans ?_
    change packetAt b (byteView (counted b t (payloadSize b m))) i = _
    rw [counted,packetWriteByte g i hi 16 (by decide) (b.packet+16) _ rfl,h.packet i hi]
    rfl

end Quic.PacketBuild.Registered
