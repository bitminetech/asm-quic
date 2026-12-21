import Proofs.QuicFrameAckSingleBinding
import Proofs.QuicFrameAckChange

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written subvalid)
open Quic.Put24.Contract (Profile)
open Quic.TPRead.Registered (decodedMemory decodedStatus)
open EthLib.Networking.Quic (Varint)

variable {p : Profile} {b : Buffers} {m t : Bytes} {i : Nat} {wire : Wire}

theorem Geometry.argNat (g : Geometry p b) (ok : i ≤ 40) :
    (arg p b i).toNat = (b.slot p).toNat + i :=
  (g.slot_part (i := i) (n := 8) (by omega) (by omega)).2

theorem Geometry.argWrite (g : Geometry p b) (ok : i ≤ 40) :
    writes p b (arg p b i) 8 :=
  .inr (.inr (.inr (g.slot_part (by omega) (by omega)).1))

theorem Geometry.argFit (g : Geometry p b) (ok : i ≤ 40) : (arg p b i).toNat+8 ≤ 2^64 :=
  subvalid g.scratch (g.slot_part (i := i) (n := 8) (by omega) (by omega)).1

def replyBytes (p : Profile) (b : Buffers) (m : Bytes) (wire : Wire) :=
  decodedMemory wire m (fun w v => written (written m (arg p b 16) w) (arg p b 24) v)

theorem arg_eq (p : Profile) (b : Buffers) (i : Nat) : arg p b i = scratchAt p b i := by
  unfold arg Vget.relativeAddress Buffers.slot scratchAt cell
  rw [BitVec.add_assoc,BitVec.ofNat_add]

theorem singleResult (wire : Wire) (p : Profile) (b : Buffers) (m : Bytes) :
    (decodedStatus wire, replyBytes p b m wire) =
    match decode wire with
    | none => (2,m)
    | some (v,xs) =>
      (0,written (written m (scratchAt p b 16) (BitVec.ofNat 64 (wire.length-xs.length)))
        (scratchAt p b 24) (BitVec.ofNat 64 v)) := by
  unfold replyBytes decodedMemory decodedStatus decode Vget.reference
  cases h : Varint.decodeList wire with
  | error _ => rfl
  | ok pair =>
    obtain ⟨n,rest⟩ := pair
    have ok : (Varint.decodeList wire).toOption = some (n,rest) := by rw [h];rfl
    obtain ⟨_,len,eq⟩ := TPRead.decoded_rest ok
    simp only [TPRead.window,List.length_take] at len
    have size : TPRead.width wire = wire.length-rest.length := by
      rw [← eq,List.length_drop];omega
    rw [arg_eq,arg_eq,size];rfl

end Quic.FrameAck.Registered
