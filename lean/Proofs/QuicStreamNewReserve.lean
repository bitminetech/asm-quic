import Proofs.QuicStreamNewScope

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.StreamFree.Registered (wordAt)
open Quic.StreamDropRx (readLE_agree read_write_eq)
open Quic.AllocSlot.Registered (referenceBytes)

variable {prof : Profile} {p : Buffers} {mem m t : Bytes} {l : Layout} {v w x : Address}
  {pick : Option Nat}


theorem Geometry.noStateOutput (g : Geometry prof p) (align : p.sp.toNat % 8 = 0)
    {j : Nat} (hj : j < p.extent) :
    ¬ ((outCell prof p).toNat ≤ p.state.toNat + j ∧ p.state.toNat + j < (outCell prof p).toNat + 8) := by
  intro hit
  have address := g.address (d := j) (n := 1) hj (by decide)
  apply g.stateApart _ List.mem_cons_self (ptr p j)
  · change p.state.toNat ≤ _ ∧ _ < p.state.toNat + p.extent
    omega
  · apply submem (g.cells align).2.read
    unfold Region.Contains
    rw [address]
    exact hit

theorem View.generationWord (h : View p mem m) (g : Geometry prof p) (room : Room p l)
    {i : Nat} (ok : i < l.count) :
    AllocSlot.readLE (AllocSlot.Registered.tableBytes mem (ptr p l.base.table).toNat)
      (i * StreamAt.stride) 4 = readLE m (l.base.slot i) 4 := by
  rw [h.tableRead g room (by unfold StreamAt.stride; omega)]
  apply readLE_agree
  intro j _
  simp only [table, StreamFree.Layout.slot, StreamAt.slotOffset, Nat.add_assoc]

theorem View.reserved (h : View p mem m) (g : Geometry prof p) (room : Room p l)
    (align : p.sp.toNat % 8 = 0) {i : Nat} (ok : i < l.count) :
    View p (referenceBytes mem (key prof p l (some (i * StreamAt.stride)))) (reserve l m i) := by
  intro j hj
  have no := g.noStateOutput align hj
  have old : mem (p.state.toNat + j) = m j := h j hj
  have gen := h.generationWord g room ok
  have off := g.tableAddress room
  have size := room.extent
  simp only [stateBytes,referenceBytes,key,AllocSlot.Registered.Public.tableRegion,if_neg no,
    AllocSlot.byteAfter,gen,reserve,StreamFree.Layout.slot,StreamAt.slotOffset]
  unfold StreamAt.stride at *
  split
  · rename_i within
    split
    · rename_i inside
      rw [if_pos (by omega)]
      congr 1
      omega
    · rename_i outside
      rw [if_neg (by omega)]
      unfold AllocSlot.Registered.tableBytes
      rw [Nat.add_sub_of_le within.1]
      exact old
  · rw [if_neg (by omega)]
    exact old

theorem outputOffset (mem : Bytes) (prof : Profile) (p : Buffers) (l : Layout) (d : Nat) :
    wordAt (referenceBytes mem (key prof p l (some d))) (outCell prof p) = BitVec.ofNat 64 d := by
  let w : Write := ⟨(outCell prof p).toNat,8,d⟩
  have eq : readLE (referenceBytes mem (key prof p l (some d))) (outCell prof p).toNat 8 =
      readLE (w.apply mem) w.offset w.width := by
    apply readLE_agree
    intro j hj
    simp only [w, Write.apply, if_pos (show (outCell prof p).toNat ≤ (outCell prof p).toNat + j ∧
      (outCell prof p).toNat + j < (outCell prof p).toNat + 8 from
      ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩), Nat.add_sub_cancel_left]
    exact AllocSlot.Registered.reference_offset mem _ d rfl j hj
  rw [wordAt,eq,read_write_eq]
  change BitVec.ofNat 64 (d % 2^64) = BitVec.ofNat 64 d
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,Nat.mod_mod]

end Quic.StreamNew.Registered
