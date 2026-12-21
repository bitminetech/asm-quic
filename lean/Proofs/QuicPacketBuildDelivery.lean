import Proofs.QuicPacketBuildCommit
import Proofs.QuicPacketBuildBlocked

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

theorem FrameData.delivery (h : FrameData b m t (answer b m)) (g : Geometry p b)
    (result : u = committed b t (payloadSize b m)) :
    Delivery b (byteView m) (answer b m) 0 (wordAt u) (byteView u) := by
  subst u
  let n := payloadSize b m
  have base : wordAt (committed b t n) b.sprec = wordAt t b.sprec := by
    simpa using committedSpace g t n 0 (by decide) (by decide)
  have header := h.header.transfer (t := committed b t n)
    (fun i hi => committedWire g t n (regionByte g.wire (Nat.lt_of_lt_of_le hi h.header.fit)))
  refine ⟨rfl,base.trans h.spaceFlags,
    (committedSpace g t n 40 (by decide) (by decide)).trans h.ackCount,
    (committedSpace g t n 48 (by decide) (by decide)).trans h.ackAt,
    (committedSpace g t n 384 (by decide) (by decide)).trans h.cryptoSent,
    (committedConn g t n 72 (by decide) (by decide)).trans h.flags,
    (committedConn g t n 224 (by decide) (by decide)).trans h.retire,
    (congrArg BitVec.toNat (committedConn g t n 2120 (by decide) (by decide))).trans h.charged,
    ?_,h.committedPacket g,h.committedNumber,header.prefixBytes,?_,header.numberBytes,?_,?_⟩
  · intro i delta eq
    obtain ⟨⟨x,hx,rfl⟩,image⟩ := h.streams i delta eq
    exact (committedStream g t n hx).updated image
  · exact fun i hi => congrArg UInt8.toBitVec (header.lengthGap i hi)
  · refine (snapshotEq ?_).trans h.output
    intro i hi
    change committed b t n (address (b.atByte (answer b m).head.size) i).toNat =
      t (address (b.atByte (answer b m).head.size) i).toNat
    rw [atByte_add]
    exact committedWire g t n (g.atByteHit (n := (answer b m).head.size+i) (by have := g.capacity m;omega))
  · exact fun i hi => congrArg UInt8.toBitVec (header.leading i hi)

theorem committedOutside (g : Geometry p b) (m : Bytes) (n : Nat) {v : Address}
    (record : ¬ b.record.Contains v)
    (number : ¬ (Region.mk (b.sprec+8) 8).Contains v) :
    committed b m n v.toNat = m v.toNat := by
  unfold committed
  split
  · rfl
  refine Eq.trans ?_ (show counted b m n v.toNat = m v.toNat from
    outsideStore (g.packetWord (i := 16) (by decide)) record)
  change ¬ ((b.sprec+8).toNat ≤ v.toNat ∧ v.toNat < (b.sprec+8).toNat+8) at number
  simp only [written,Quic.HeapAlloc.Write.apply,number,if_false]

theorem DataKeep.committedBytes (h : DataKeep p b m t) (g : Geometry p b)
    (result : u = committed b t n) : DataKeep p b m u := by
  subst u
  intro v safe
  exact (committedOutside g _ _ safe.2.1 (safe.1 _ List.mem_cons_self)).trans (h v safe)

theorem FrameReply.fixed (h : FrameReply p b r targets m t u) (g : Geometry p b)
    (head : HeaderWritten p b m t slots xs gap) : DataKeep p b m u :=
  fun v safe => (h.keep v (g.framesClean safe)).trans (head.keep g v safe)

theorem Prefix.keep (h : Prefix p b m t slots xs) (g : Geometry p b) : DataKeep p b m t := by
  intro v safe
  obtain ⟨a,put,bank⟩ := h.written
  have at0 : b.atByte 0 = b.cursor := by simp [Buffers.atByte]
  rw [← at0] at put
  rw [bank.outside _ safe.2.2.2,g.outsideWire (by simpa using h.fit) put _ safe.2.2.1]
  erw [numbered,outsideStore (g.packetWord (i := 24) (by decide)) safe.2.1,identifiedOutside g m safe.2.1]

theorem Installed.committedBank (bank : Installed p b orig t slots) (g : Geometry p b)
    (result : u = committed b t n) : Installed p b u u slots := by
  subst u
  refine ⟨fun _ _ => rfl,?_,bank.aligned⟩
  intro d w mem
  refine (sameWord g.scratch (bank.aligned d w mem).1 ?_).trans (bank.value d w mem)
  intro v hv
  have stk := submem (Geometry.scratchStack p b) hv
  apply committedOutside g
  · exact fun hit => g.recordStack _ hit stk
  · exact fun hit => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v
      (submem (g.spaceRead (i := 8) (by decide)) hit) stk

end Quic.PacketBuild.Registered
