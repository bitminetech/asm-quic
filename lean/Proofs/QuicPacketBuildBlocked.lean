import Proofs.QuicPacketBuildFrameData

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

def blockedHeader (b : Buffers) (m : Bytes) : Header :=
  ⟨longBytes b m,0,[],false⟩

def blockedResult (b : Buffers) (m : Bytes) : Result :=
  ⟨blockedHeader b m,prepare (readRequest b m) (initial b) (blockedHeader b m),b.number⟩

theorem blockedEq (g : Geometry p b) (m : Bytes) (init : b.space = 0)
    (bad : retryBudget b < retryCount b) : answer b m = blockedResult b m := by
  change reference (readRequest b m) (initial b) = _
  rw [reference,selectedBlocked g m init bad]
  rfl

theorem Prefix.blockedRecord (h : Prefix p b m t slots (longBytes b m)) (g : Geometry p b)
    (i : Nat) (hi : i < 160) :
    packetAt b (byteView t) i = (blockedResult b m).frames.app.packet i := by
  obtain ⟨a,put,bank⟩ := h.written
  have at0 : b.atByte 0 = b.cursor := by simp [Buffers.atByte]
  rw [← at0] at put
  have hit : b.record.Contains (address b.packet i) := regionByte g.record hi
  have eq := (bank.record g hit).trans
    (g.outsideWire (by simpa using h.fit) put _ (g.recordWire _ hit))
  refine (congrArg UInt8.toBitVec eq).trans ?_
  change packetAt b (byteView (numbered b m)) i =
    packet (readRequest b m) (blockedHeader b m) i
  rw [numberedByte g m i hi,packet]
  simp only [blockedHeader,Header.size,Header.lengthAt,readRequest,request,frames,zeroByte]
  grind [zeroByte]

theorem Prefix.blockedData (h : Prefix p b m t slots (longBytes b m)) (g : Geometry p b)
    (init : b.space = 0) (bad : retryBudget b < retryCount b)
    (fields : Inputs b prior) (old : Views prior m) : FrameData b m t (answer b m) := by
  have same (x : Address) (hit : inside b.state x 8) : wordAt t x = prior x :=
    (h.read g hit).trans (old _ (subvalid g.state hit)).symm
  have sp (i : Nat) (fit : i+8 ≤ 496) := same _ (g.spaceRead fit)
  have conn (i : Nat) (fit : i+8 ≤ 2520) := same _ (g.connectionRead fit)
  have base : wordAt t b.sprec = prior b.sprec := by simpa using sp 0 (by decide)
  rw [blockedEq g m init bad]
  refine ⟨h.blockedView g,base.trans fields.keys,(sp 40 (by decide)).trans fields.ackCount,
    (sp 48 (by decide)).trans fields.ackAt,(sp 384 (by decide)).trans fields.cryptoSent,
    (conn 72 (by decide)).trans fields.controls,?_,
    (congrArg BitVec.toNat (conn 2120 (by decide))).trans fields.charged,?_,
    h.blockedRecord g,(sp 8 (by decide)).trans fields.number,rfl⟩
  · refine (conn 224 (by decide)).trans (fields.retire.trans ?_)
    change _ = (if b.pending then b.q.sequence else (0xffffffffffffffff : UInt64)).toBitVec
    split <;> rfl
  · intro i delta eq
    change none = some delta at eq
    contradiction

end Quic.PacketBuild.Registered
