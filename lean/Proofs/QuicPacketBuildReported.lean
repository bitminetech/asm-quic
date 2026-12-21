import Proofs.QuicPacketBuildDelivery
import Proofs.QuicPacketBuildRestore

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

structure Reported (p : Profile) (b : Buffers) (m t : Bytes) (slots : List (Nat × Address)) : Prop where
  data : FrameData b m t (answer b m)
  keep : DataKeep p b m t
  bank : Installed p b t t slots
  count : (wordAt t (scratchAt p b 24)).toNat = payloadSize b m

structure Published (p : Profile) (b : Buffers) (m t : Bytes) (slots : List (Nat × Address)) : Prop where
  delivered : Delivery b (byteView m) (answer b m) 0 (wordAt t) (byteView t)
  keep : DataKeep p b m t
  bank : Installed p b t t slots

theorem Reported.finish (h : Reported p b m t slots) (g : Geometry p b)
    (result : u = committed b t (payloadSize b m)) : Published p b m u slots :=
  ⟨h.data.delivery g result,h.keep.committedBytes g result,h.bank.committedBank g result⟩

theorem Prefix.finishBlocked {bankSlots : List (Nat × Address)}
    (h : Prefix p b m t bankSlots (longBytes b m)) (g : Geometry p b)
    (init : b.space = 0) (bad : retryBudget b < retryCount b)
    (fields : Inputs b prior) (old : Views prior m) (sub : slots ⊆ bankSlots) : Published p b m t slots := by
  have eq : t = committed b t (payloadSize b m) := by
    rw [payloadSize,blockedEq g m init bad]
    rfl
  obtain ⟨_,_,bank⟩ := h.written
  have saved : Installed p b _ t slots := ⟨bank.outside,fun i w mem => bank.value i w (sub mem),
    fun i w mem => bank.aligned i w (sub mem)⟩
  exact ⟨(h.blockedData g init bad fields old).delivery g eq,h.keep g,saved.committedBank g eq⟩

theorem Reported.countedNumber (h : Reported p b m t slots) (g : Geometry p b)
    (store : u = counted b t n) : wordAt u (b.sprec+8) = b.number.toBitVec := by
  subst u
  have hit : inside b.state (b.sprec+8) 8 := g.spaceRead (i := 8) (by decide)
  refine (sameWord g.state hit ?_).trans h.data.number
  intro x hx
  exact outsideStore (g.packetWord (i := 16) (by decide))
    ((List.pairwise_cons.mp g.apart).1 _ (by simp) x hx)

theorem Geometry.countWrite (g : Geometry p b) : writes p b (b.packet+16) 8 :=
  .inr (.inl (g.packetWord (i := 16) (by decide)))

theorem Geometry.reportRead (g : Geometry p b) : reads p b (scratchAt p b 24) 8 :=
  .inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack p b) g.framesOut)))

theorem numberWrite (p : Profile) (b : Buffers) : writes p b (b.sprec+8) 8 :=
  .inl ⟨⟨b.sprec+8,8⟩,List.mem_cons_self,⟨Nat.le_refl _,Nat.le_refl _⟩⟩

theorem Geometry.numberRead (g : Geometry p b) : reads p b (b.sprec+8) 8 :=
  .inl (g.spaceRead (i := 8) (by decide))

end Quic.PacketBuild.Registered
