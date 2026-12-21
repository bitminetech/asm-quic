import Proofs.QuicPacketBuildCleared
import Proofs.QuicPacketBuildOffsets

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid written)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
  {v w : Address}

theorem Geometry.packetWord (g : Geometry p b) {i : Nat} (fit : i+8 ≤ 160) :
    inside b.record (b.packet + BitVec.ofNat 64 i) 8 := inside_offset g.record fit (by decide)

theorem Geometry.packetBase (g : Geometry p b) : inside b.record b.packet 8 := by
  simpa using g.packetWord (i := 0) (by decide)

theorem Geometry.packetWordAligned (g : Geometry p b) {i : Nat} (fit : i+8 ≤ 160)
    (al : i%8 = 0) : (b.packet + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have pos : (b.packet + BitVec.ofNat 64 i).toNat = b.packet.toNat+i :=
    offset_nat g.record fit (by decide)
  rw [pos,Nat.add_mod,g.aligned _ (by simp),al]

theorem Geometry.numberAligned (g : Geometry p b) : (b.sprec+8).toNat%8 = 0 := by
  have off : b.spaceOffset + 496 ≤ b.q.arena := by
    have := g.tableEnd
    have := g.conn
    have := g.space
    unfold Buffers.spaceOffset
    omega
  have pos : b.sprec.toNat = b.arena.toNat+b.spaceOffset := by
    rw [← spaceAddress]
    exact offset_nat g.state off (by decide)
  have pn : (b.sprec+8).toNat = b.sprec.toNat + 8 :=
    offset_nat (subvalid g.state g.spaceRange) (d := 8) (w := 8) (by change 8+8 ≤ 496;decide) (by decide)
  rw [pn,pos,Buffers.spaceOffset]
  have := g.aligned b.arena (by simp)
  have := g.connAlign
  omega

theorem Installed.packetStore (bank : Installed p b m t slots) (g : Geometry p b)
    (hit : inside b.record v 8) (store : u = written t v w) :
    Installed p b (written m v w) u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x away
    simp only [written,Quic.HeapAlloc.Write.apply,bank.outside x away]
  · intro d value live
    refine (sameWord g.scratch (bank.aligned d _ live).1 ?_).trans (bank.value d _ live)
    intro x here
    have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat + 8) :=
      fun h => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 (b.stack p)
        (by simp) x (submem hit h) (submem (Geometry.scratchStack p b) here)
    simp only [written,Quic.HeapAlloc.Write.apply,miss,if_false]

def identified (b : Buffers) (m : Bytes) :=
  written (written (cleared b m) b.packet (BitVec.ofNat 64 b.start))
    (b.packet+32) (BitVec.ofNat 64 b.space)

def numbered (b : Buffers) (m : Bytes) :=
  written (identified b m) (b.packet+24) b.number.toBitVec

theorem Installed.stateWord (bank : Installed p b m t slots) (g : Geometry p b)
    (hit : inside b.state v 8) : wordAt t v = wordAt m v := by
  apply sameWord g.state hit
  intro x here
  exact bank.outside _ (fun w => (List.pairwise_cons.mp g.apart).1 (b.stack p)
    (by simp) x here (submem (Geometry.scratchStack p b) w))

theorem identifiedOutside (g : Geometry p b) (m : Bytes) {x : Address} (hit : ¬ b.record.Contains x) :
    identified b m x.toNat = m x.toNat := by
  have miss (v : Address) (ok : inside b.record v 8) :
      ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat + 8) := fun h => hit (submem ok h)
  change ¬ (b.packet.toNat ≤ x.toNat ∧ x.toNat < b.packet.toNat + 160) at hit
  simp only [identified,written,Quic.HeapAlloc.Write.apply,miss _ g.packetBase,
    miss _ g.packetID,cleared,hit,if_false]

theorem Installed.number (bank : Installed p b (identified b m) t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.sprec+8) = wordAt m (b.sprec+8)) :
    wordAt t (b.sprec+8) = b.number.toBitVec := by
  have hit : inside b.state (b.sprec+8) 8 := g.spaceRead (i := 8) (by decide)
  rw [bank.stateWord g hit,← fields.number,initial]
  exact sameWord g.state hit fun x hx => identifiedOutside g m
    ((List.pairwise_cons.mp g.apart).1 b.record (by simp) x hx)

end Quic.PacketBuild.Registered
