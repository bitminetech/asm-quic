import Proofs.QuicPacketBuildFrameSlots
import Proofs.QuicAppFramesDataView
import Proofs.QuicAppFramesGateInput
import Expected.QuicPacketBuildData
import Expected.QuicFramesOutData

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


def stamped (b : Buffers) (m : Bytes) (xs : List UInt8) (gap : Nat) :=
  written (withLength b m xs.length gap) (b.packet+8) (BitVec.ofNat 64 (sizeWithPN xs gap))

theorem outsideStore {x v w : Address} (hit : inside b.record x 8)
    (out : ¬ b.record.Contains v) : written m x w v.toNat = m v.toNat := by
  have miss : ¬ (x.toNat ≤ v.toNat ∧ v.toNat < x.toNat+8) := fun here => out (submem hit here)
  simp only [written,Quic.HeapAlloc.Write.apply,miss,if_false]

theorem HeaderWritten.outside (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b)
    (v : Address) (stack : ¬ (b.scratch p).Contains v) (wire : ¬ b.wire.Contains v) :
    t v.toNat = stamped b m xs gap v.toNat := by
  obtain ⟨a,c,first,last,bank⟩ := h.data
  have at0 : b.atByte 0 = b.cursor := by simp [Buffers.atByte]
  rw [← at0] at first
  have fit := h.fit
  unfold sizeWithPN at fit
  have eq : c v.toNat = withLength b m xs.length gap v.toNat :=
    (g.outsideWire (by change b.start+(xs.length+gap)+4 ≤ 1184;omega) last v wire).trans
      (g.outsideWire (by omega) first v wire)
  rw [bank.outside _ stack]
  simp only [stamped,written,Quic.HeapAlloc.Write.apply,eq]

theorem HeaderWritten.state (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b)
    (v : Address) (hit : b.state.Contains v) : t v.toNat = m v.toNat := by
  have out : ¬ b.record.Contains v := (List.pairwise_cons.mp g.apart).1 _ (by simp) v hit
  have stack : ¬ (b.scratch p).Contains v :=
    fun hs => (List.pairwise_cons.mp g.apart).1 _ (by simp) v hit
      (submem (Geometry.scratchStack p b) hs)
  erw [h.outside g v stack (g.stateWire _ hit),stamped,
    outsideStore (g.packetWord (i := 8) (by decide)) out,withLength]
  split
  · erw [numbered,outsideStore (g.packetWord (i := 24) (by decide)) out,identifiedOutside g m out]
  · erw [outsideStore (g.packetWord (i := 56) (by decide)) out,numbered,
      outsideStore (g.packetWord (i := 24) (by decide)) out,identifiedOutside g m out]

theorem HeaderWritten.record (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b)
    (v : Address) (hit : b.record.Contains v) : t v.toNat = stamped b m xs gap v.toNat := by
  have stack : ¬ (b.scratch p).Contains v := by
    intro hs
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) v hit
      (submem (Geometry.scratchStack p b) hs)
  exact h.outside g _ stack (g.recordWire _ hit)

theorem HeaderWritten.same (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b)
    (old : Views prior m) (cur : Views now t) (v : Address) (hit : inside b.state v 8) :
    now v = prior v := by
  rw [cur _ (subvalid g.state hit),old _ (subvalid g.state hit)]
  exact sameWord g.state hit (h.state g)

theorem packetNat (g : Geometry p b) (i : Nat) (fit : i+8 ≤ 160) :
    (b.packet+BitVec.ofNat 64 i).toNat = b.packet.toNat+i :=
  offset_nat g.record fit (by decide)

theorem HeaderWritten.gateWords (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b)
    (cur : Views now t) :
    now (b.packet+32) = BitVec.ofNat 64 b.space ∧
    now (b.packet+40) = b.gate.packetFlags.toBitVec ∧
    now (b.packet+48) = b.gate.referenceCount.toBitVec := by
  have n8 : (b.packet+8).toNat = b.packet.toNat+8 := packetNat g 8 (by decide)
  have n24 : (b.packet+24).toNat = b.packet.toNat+24 := packetNat g 24 (by decide)
  have n32 : (b.packet+32).toNat = b.packet.toNat+32 := packetNat g 32 (by decide)
  have n56 : (b.packet+56).toNat = b.packet.toNat+56 := packetNat g 56 (by decide)
  have field (i : Nat) (lo : 32 ≤ i) (hi : i+8 ≤ 56) :
      now (b.packet+BitVec.ofNat 64 i) = wordAt (identified b m) (b.packet+BitVec.ofNat 64 i) := by
    have pos := packetNat g i (by omega)
    have hit := g.packetWord (i := i) (by omega)
    rw [cur _ (subvalid g.record hit),sameWord g.record hit (h.record g),stamped,
      wordPreserved _ _ _ _ (by omega),withLength]
    split
    · exact wordPreserved _ _ _ _ (by omega)
    · rw [wordPreserved _ _ _ _ (by omega),numbered,wordPreserved _ _ _ _ (by omega)]
  have zero (i : Nat) (lo : 40 ≤ i) (hi : i+8 ≤ 56) : now (b.packet+BitVec.ofNat 64 i) = 0 := by
    have pos := packetNat g i (by omega)
    rw [field i (by omega) hi,identified,wordPreserved _ _ _ _ (by omega),
      wordPreserved _ _ _ _ (by omega),cleared_word g m (by omega)]
  rw [g.emptyFlags,g.emptyRefs]
  exact ⟨(field 32 (by decide) (by decide)).trans (wordWritten _ _ _),
    zero 40 (by decide) (by decide),zero 48 (by decide) (by decide)⟩

end Quic.PacketBuild.Registered
