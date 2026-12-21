import Proofs.QuicStreamTellOpenMemory
import Proofs.QuicStreamTell

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Action.Registered (address)

variable {b : Buffers} {p : Profile} {m t : Bytes} {count n base : Nat}
    {v w kind : Address} {xs ys : List UInt8}

theorem byteRun.append (x : byteRun m base xs) (y : byteRun m (base+xs.length) ys) :
    byteRun m base (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h,x i h]
  · rw [List.getElem_append_right (by omega)]
    simp only [List.length_append] at hi
    have e := y (i-xs.length) (by omega)
    rwa [show base+xs.length+(i-xs.length) = base+i by omega] at e

theorem byteRun.keep (x : byteRun m base xs)
    (same : ∀ i, base ≤ i → i < base + xs.length → t i = m i) : byteRun t base xs := by
  intro i hi
  rw [same _ (by omega) (by omega),x i hi]

theorem leByte (w : Word) (i : Nat) (hi : i < 8) :
    (Notice.le w)[i]'(by simpa using hi) = UInt8.ofBitVec (Action.byte w.toNat i) := by
  simp [Notice.le,Action.byte]
  rfl

theorem writtenBytes (m : Bytes) (v w : Address) :
    byteRun (written m v w) v.toNat (Notice.le w) := by
  intro i hi
  have h : i < 8 := by simpa using hi
  rw [leByte _ _ h]
  unfold written HeapAlloc.Write.apply
  dsimp only
  rw [if_pos (by omega),Nat.add_sub_cancel_left]
  apply UInt8.toNat_inj.mp
  simp [Action.byte,EthLib.Base.ByteOrder.toLE,Vector.getD,h,Nat.shiftRight_eq_div_pow]
  rfl

theorem byteRun.word (run : byteRun m base xs) (w : Address) (eq : v.toNat = base + xs.length) :
    byteRun (written m v w) base (xs ++ Notice.le w) := by
  apply byteRun.append
  · apply run.keep
    intro i _ hi
    exact if_neg (by dsimp;omega)
  · rw [← eq]
    exact writtenBytes _ _ _

theorem postedNat (_g : Geometry p b) {i : Nat} (hi : i < b.capacity) :
    posted b m kind count n (b.actions.toNat+i) =
      UInt8.ofBitVec (Action.stateByte (fun j => (m (b.actions.toNat+j)).toBitVec)
        (some (actionCommit kind count n)) i) := by
  unfold posted
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

theorem ListReady.position (data : ListReady b m count n) (g : Geometry p b) :
    (actionRecord b count).toNat = b.actions.toNat + (24+count) :=
  offset_nat g.list data.enough (by have := data.width;omega)

theorem ListReady.header (data : ListReady b m count n) (g : Geometry p b) (kind : Address) :
    byteRun (posted b m kind count n) (actionRecord b count).toNat
      (Notice.le (BitVec.ofNat 64 n) ++ Notice.le kind) := by
  have cap := data.enough
  have wide := data.width
  have sz := g.size
  rw [data.position g]
  apply byteRun.append
  · intro i hi
    have h : i < 8 := by simpa using hi
    rw [leByte _ _ h,Nat.add_assoc,postedNat g (by omega)]
    simp only [Action.stateByte,actionCommit,Action.actionByte,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,if_pos h]
  · intro i hi
    have h : i < 8 := by simpa using hi
    rw [leByte _ _ h,Notice.le_length,Nat.add_assoc,Nat.add_assoc,postedNat g (by omega)]
    simp only [Action.stateByte,actionCommit,Action.actionByte,Action.actionHeader]
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,if_neg (by omega),
      if_pos (by omega),Nat.add_sub_cancel_left]

end Quic.StreamTell.Registered
