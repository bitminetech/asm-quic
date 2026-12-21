import Proofs.QuicFramesOutReport
import Proofs.QuicFramesOutPublicResult
import Proofs.QuicAppFramesDataView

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

abbrev byteView := AppFrames.Registered.byteView
abbrev Views := AppFrames.Registered.Views

def readRequest (b : Buffers) (m : Bytes) := request b (wordAt m) (byteView m)
def answer (b : Buffers) (m : Bytes) := outcome b (wordAt m) (byteView m)

def DataKeep (p : Profile) (b : Buffers) (orig m : Bytes) :=
  ∀ v : Address, untouched p b v → m v.toNat = orig v.toNat

def WireView (b : Buffers) (m : Bytes) (xs : List UInt8) :=
  ∀ i (hi : i < xs.length), m (b.atByte i).toNat = xs[i]

def PacketView (b : Buffers) (m : Bytes) (packet : StreamOut.Packet) :=
  ∀ i < 160, packetAt b (byteView m) i = packet i

def Leading (b : Buffers) (orig m : Bytes) :=
  ∀ i < b.start, m (address b.output i).toNat = orig (address b.output i).toNat

structure DataView (p : Profile) (b : Buffers) (orig m : Bytes) (s : State) : Prop where
  within : Within (readRequest b orig) b.sent b.cryptoSent.toNat s
  keep : DataKeep p b orig m
  spaceFlags : wordAt m b.sprec = s.app.gate.spaceFlags.toBitVec
  ackCount : wordAt m (b.sprec+40) = s.ackCount.toBitVec
  ackAt : wordAt m (b.sprec+48) = s.ackAt.toBitVec
  cryptoSent : wordAt m (b.sprec+384) = s.sent.toBitVec
  flags : wordAt m (b.connection+72) = s.app.flags.toBitVec
  retirement : wordAt m (b.connection+224) = (s.app.retirement b.q).toBitVec
  charged : (wordAt m (b.connection+2120)).toNat = s.app.connSent
  changed : ∀ i delta, s.app.changed i = some delta →
    (∃ y ∈ b.slots, y.index = i) ∧ Updated (b.stream i) (wordAt m) delta
  packet : PacketView b m s.app.packet
  packetFlags : wordAt m (b.packet+40) = s.app.gate.packetFlags.toBitVec
  used : wordAt m (b.packet+48) = s.app.gate.referenceCount.toBitVec
  wire : WireView b m s.app.wire
  leading : Leading b orig m
  /-- Until the first assigned stream is processed, its entire input image
      and the links of every slot still agree with entry memory. -/
  unvisited : (∀ i, s.app.changed i = none) → ∀ x ∈ b.slots,
    SlotWords (b.stream x.index) (wordAt orig) (wordAt m)

theorem DataView.room (h : DataView p b orig m q) : b.start + q.app.wire.length ≤ 1184 :=
  h.within.room

theorem Geometry.stateWire (g : Geometry p b) : b.state.Disjoint b.wire :=
  (List.pairwise_cons.mp g.apart).1 _ (by simp)

theorem Geometry.recordWire (g : Geometry p b) : b.record.Disjoint b.wire :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)

theorem Geometry.recordStack (g : Geometry p b) : b.record.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)

theorem Geometry.wireStack (g : Geometry p b) : b.wire.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).2).1 _ (by simp)

theorem byteAddr (b : Buffers) (n : Nat) :
    b.atByte n = address b.output (b.start+n) := by
  simp only [Buffers.atByte,Buffers.cursor,address,BitVec.add_assoc,BitVec.ofNat_add]

theorem Geometry.atByteHit (g : Geometry p b) (fit : b.start + n < 1184) :
    b.wire.Contains (b.atByte n) := by
  rw [byteAddr]
  exact regionByte g.wire fit

theorem Geometry.atByteNat (g : Geometry p b) (fit : b.start + n ≤ 1184) :
    (b.atByte n).toNat = b.output.toNat + (b.start+n) := by
  rw [byteAddr]
  exact offset_nat (r := ⟨b.output,1200⟩) g.tag (d := b.start+n) (w := 1) (by change _ ≤ 1200;omega) (by decide)

theorem Geometry.limitNat (g : Geometry p b) :
    b.limit.toNat = b.output.toNat + 1184 :=
  offset_nat (r := ⟨b.output,1200⟩) g.tag (d := 1184) (w := 1) (by change _ ≤ 1200;decide) (by decide)

end Quic.FramesOut.Registered
