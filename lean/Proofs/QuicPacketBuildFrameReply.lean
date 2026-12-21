import Proofs.QuicPacketBuildFramePermissions
import Proofs.QuicPacketBuildFrameResult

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
variable {orig u : Bytes}

def DataKeep (p : Profile) (b : Buffers) (m t : Bytes) :=
  ∀ v : Address, untouched p b v → t v.toNat = m v.toNat

theorem HeaderWritten.keep (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b) :
    DataKeep p b m t := by
  intro v safe
  have out := safe.2.1
  erw [h.outside g v safe.2.2.2 safe.2.2.1,stamped,
    outsideStore (g.packetWord (i := 8) (by decide)) out,withLength]
  split
  · erw [numbered,outsideStore (g.packetWord (i := 24) (by decide)) out,identifiedOutside g m out]
  · erw [outsideStore (g.packetWord (i := 56) (by decide)) out,numbered,
      outsideStore (g.packetWord (i := 24) (by decide)) out,identifiedOutside g m out]

structure FrameReply (p : Profile) (b : Buffers) (r : Address) (targets : FrameTargets)
    (orig t u : Bytes) : Prop where
  geometry : FramesOut.Registered.Geometry p (frameBuf p b (payloadStart b) r targets)
  delivered : FramesOut.Registered.Delivery (frameBuf p b (payloadStart b) r targets) (byteView t)
    (answer b orig).frames 0 (wordAt u) (byteView u)
  keep : FramesOut.Registered.DataKeep p (frameBuf p b (payloadStart b) r targets) t u

theorem FrameReply.number (h : FrameReply p b r targets m t u) (g : Geometry p b)
    (head : HeaderWritten p b m t slots xs gap) (fields : Inputs b prior) (old : Views prior m) :
    wordAt u (b.sprec+8) = b.number.toBitVec := by
  let a := frameBuf p b (payloadStart b) r targets
  have geom := h.geometry
  have fit : 344+496*a.space+8+8 ≤ 2520 := by have := geom.space;change a.space ≤ 2 at this;omega
  have sep : ∀ x : FramesOut.Registered.Field, x.index a + 8 ≤ 344+496*a.space+8 ∨
      344+496*a.space+8+8 ≤ x.index a := by
    intro x
    have lim : a.space ≤ 2 := geom.space
    cases x <;> simp only [FramesOut.Registered.Field.index] <;> omega
  have addr : b.sprec+8 = a.connection + BitVec.ofNat 64 (344+496*a.space+8) := by
    rw [BitVec.ofNat_add _ 8,← BitVec.add_assoc]
    rfl
  have hit := g.spaceRead (i := 8) (by decide)
  have valid : (Region.mk (b.sprec+8) 8).Valid := subvalid g.state hit
  refine (sameWord valid ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans
    ((head.same g old (now := wordAt t) (fun _ _ => rfl) _ hit).trans fields.number)
  intro v hv
  rw [addr] at hv
  exact h.keep _ (geom.connClean fit sep hv)

def frameFree (p : Profile) (slots : List (Nat × Address)) :=
  ∀ d ∈ slots.map Prod.fst, d+8 ≤ sharedOffset p ∨ sharedOffset p+40 ≤ d

theorem FrameReply.saved (h : FrameReply p b r targets orig t u) (g : Geometry p b)
    (bank : Installed p b m t slots)
    (free : frameFree p slots) : Installed p b u u slots := by
  refine ⟨fun _ _ => rfl,?_,bank.aligned⟩
  intro d w mem
  obtain ⟨fit,loc,_⟩ := bank.aligned d w mem
  have valid : (Region.mk (cell p b d) 8).Valid := subvalid g.scratch fit
  refine (sameWord valid ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans (bank.value d w mem)
  intro v hit
  have live := submem (Geometry.scratchStack _ _) (submem fit hit)
  refine h.keep v ⟨?_,fun pkt => g.recordStack v pkt live,?_,?_,?_⟩
  · intro z hz h
    exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v
      (submem (g.changedInside (List.mem_cons_of_mem _ hz)) h) live
  · exact fun wire => g.wireStack v wire live
  · intro out
    change (scratchAt p b 24).toNat ≤ v.toNat ∧ v.toNat < (scratchAt p b 24).toNat+8 at out
    rw [g.sharedNat (by decide)] at out
    have := free d (List.mem_map.mpr ⟨(d,w),mem,rfl⟩)
    simp only [Region.Contains] at hit
    omega
  · intro stk
    have last := stk.2
    have bound := g.framesStackEnd (r := r) (targets := targets) (n := payloadStart b)
    change v.toNat < ((frameBuf p b (payloadStart b) r targets).stack p).base.toNat + FramesOut.Registered.writable p at last
    change _ + (FramesOut.Registered.writable p + p.stack) = _ at bound
    have : (cell p b d).toNat ≤ v.toNat := hit.1
    omega

end Quic.PacketBuild.Registered
