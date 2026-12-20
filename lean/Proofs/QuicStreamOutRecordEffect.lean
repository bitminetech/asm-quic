import Proofs.QuicStreamOutRecordData

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (submem)

def byteView (m : Bytes) : Byte := fun v => (m v.toNat).toBitVec

def Appended (b : Buffers) (c : Control) (count : UInt64) (m t : Bytes) :=
  ∀ i < 160, packetAt b (byteView t) i =
    AddRef.append (packetAt b (byteView m)) count.toNat
      (StreamRef.reference c.kind b.q.generation.toBitVec (b.q.slot.toBitVec.setWidth 64)) i

def RecordOnly (b : Buffers) (s t : Bytes) :=
  ∀ v : Address, ¬ b.record.Contains v → t v.toNat = s v.toNat

variable {p : Profile} {b : Buffers} {m s t : Bytes} {c : Control} {count : UInt64}
    {slots : List (Nat × Address)}

theorem Geometry.recordHit (g : Geometry p b) {i : Nat} (hi : i < 160) :
    b.record.Contains (StreamRead.address b.packet i) :=
  offset_in g.record (includes (Nat.le_refl 160)) hi

theorem Installed.packet (bank : Installed p b m s slots) (g : Geometry p b)
    (keep : RecordOnly b s t) :
    ∃ u, RecordOnly b m u ∧ Installed p b u t slots ∧
      ∀ v : Address, b.record.Contains v → u v.toNat = t v.toNat := by
  classical
  let next : Bytes := fun i => if b.record.Contains (BitVec.ofNat 64 i) then t i else m i
  have eq (v : Address) :
      next v.toNat = if b.record.Contains v then t v.toNat else m v.toNat := by
    simp only [next,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨next,?_,⟨?_,?_,bank.aligned⟩,?_⟩
  · intro v away
    rw [eq,if_neg away]
  · intro v away
    rw [eq]
    split
    · rfl
    next miss => exact (keep v miss).trans (bank.outside v away)
  · intro d w mem
    refine (sameWord g.scratch (bank.aligned d w mem).1 ?_).trans (bank.value d w mem)
    intro v live
    exact keep v (fun hit => g.recordStack v hit (submem (Geometry.scratchStack _ _) live))
  · intro v hit
    rw [eq,if_pos hit]

theorem Installed.appendRecord (bank : Installed p b m s slots) (g : Geometry p b)
    (write : Appended b c count s t) (keep : RecordOnly b s t) :
    ∃ u, Appended b c count m u ∧ RecordOnly b m u ∧ Installed p b u t slots := by
  obtain ⟨u,frame,installed,same⟩ := bank.packet g keep
  refine ⟨u,?_,frame,installed⟩
  intro i hi
  have original : packetAt b (byteView s) i = packetAt b (byteView m) i :=
    congrArg UInt8.toBitVec (bank.record g (g.recordHit hi))
  refine (congrArg UInt8.toBitVec (same _ (g.recordHit hi))).trans ((write i hi).trans ?_)
  unfold AddRef.append
  rw [original]

end Quic.StreamOut.Registered
