import Proofs.QuicTPReadCIDRounds
import Proofs.QuicTPReadRestore

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid subinside submem)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


theorem LoopMemory.payload {slots : List (Nat × Address)} {q : Pending} {body : Wire}
    (h : LoopMemory p b m t cur body q slots) (g : Geometry p b)
    (seg : Segment b m cur last wire) : Segment b t cur last wire := by
  refine ⟨seg.lower,seg.upper,seg.size,?_⟩
  intro i hi
  have hit := offset_in g.input seg.inside_input hi
  have pos : (cur + BitVec.ofNat 64 i).toNat = cur.toNat + i := by
    have := seg.size
    exact Quic.Copy.address_toNat _ _ (by omega)
  rw [← pos,h.words.input g hit,pos,seg.byte i hi]

theorem Segment.exclusive (seg : Segment b m cur last wire) :
    last = relativeAddress cur wire.length := by
  apply BitVec.eq_of_toNat_eq
  have pos : (relativeAddress cur wire.length).toNat = cur.toNat + wire.length :=
    Quic.Copy.address_toNat cur _ (by have := seg.size;omega)
  rw [pos,seg.size]

theorem StagedID.beforeSlot (h : StagedID p b m t wire i) (g : Geometry p b)
    {d : Nat} (lo : d + 8 ≤ stageOffset p - 64) :
    wordAt t (cell p b d) = wordAt m (cell p b d) := by
  have valid : d+8 ≤ frame p := by
    have upper : stageOffset p - 64 ≤ frame p := by cases p <;> decide
    omega
  apply h.word _ (g.frameFit valid)
  right
  have pos : (cell p b d).toNat = (b.fp p).toNat + d := offset_nat g.frameValid valid (by decide)
  have := g.slot_nat
  have := g.stage_nat
  have low : 64 ≤ stageOffset p := by cases p <;> decide
  omega

end Quic.TPRead.Registered
