import Std.Tactic.BVDecide
import Expected.QuicAppPendingBaseline

namespace Quic.AppPending.Baseline

set_option linter.unusedSimpArgs false

open Quic.Baseline
open Quic.Expected.AppPending
open Quic.Expected.AppPending.Baseline

theorem address_contains (r : Region) (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (address r.base i) := by
  have noWrap : r.base.toNat + i < 2^64 := by
    have := valid
    unfold Region.Valid at this
    omega
  have small : i < 2^64 := by omega
  simp [Region.Contains, address, BitVec.toNat_add, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt noWrap]
  omega

theorem byteFrame (m : ByteMemory) (a : Arguments) (value : Address)
    (valid : a.outputRegion.Valid) (p : Address) (outside : ¬a.outputRegion.Contains p) :
    write64 m a.output value p = m p := by
  unfold write64
  apply if_neg
  intro hi
  have eq : address a.output (p - a.output).toNat = p := by
    unfold address
    rw [BitVec.ofNat_toNat]
    bv_omega
  apply outside
  rw [← eq]
  exact address_contains _ valid hi

private theorem byteLow (m : ByteMemory) (a : Address) :
    (read64 m a).truncate 8 = m a := by
  simp only [read64, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons,
    List.foldl_nil, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rw [BitVec.truncate]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft]

theorem readOwnOutput (m : ByteMemory) (a v : Address) :
    read64 (write64 m a v) a = v := by
  unfold read64 write64
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons, List.foldl_nil, Nat.reduceMul]
  have sub (i : Nat) : (a + BitVec.ofNat 64 i - a).toNat = i % 2^64 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  simp only [sub, Nat.reduceMod, Nat.reduceLT, if_pos, Nat.reduceMul]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
    j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
    j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨
    j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨
    j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨
    j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨
    j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]

theorem portableOutput (m : ByteMemory) (base stop sp : Address)
    (a : Arguments) (slots : List Address) :
    expected m a.state a.offset a.selector slots = (publicInputs base stop sp a m slots).expected := by
  let conn := connection m (connectionAddress m a.state a.offset)
  let table := tableAddress m a.state
  let streams := fun i => stream m (slotAddress table i)
  let scrub := fun (s : Quic.Reference.AppPending.Stream) =>
    {s with lost := (s.lost.truncate 8).zeroExtend 64}
  let view : Address → PublicSlot := fun i => ⟨read64 m (slotAddress table i + 24), (streams i).id,
        (streams i).flags, m (slotAddress table i + 128), (streams i).sent,
        (streams i).written, (streams i).limit⟩
  have viewSpec (i : Address) : (view i).reference = scrub (streams i) := by
    simp [view, PublicSlot.reference, scrub, streams, stream, byteLow]
  change (if Quic.Reference.AppPending.pending conn (slots.map streams) (read64 m a.selector) then 1 else 0) =
    (if Quic.Reference.AppPending.pending conn
      ((slots.map view).map PublicSlot.reference) (read64 m a.selector) then 1 else 0)
  rw [List.map_map]
  have mapped : PublicSlot.reference ∘ view = scrub ∘ streams := funext viewSpec
  rw [mapped]
  have scrubReady (st : Quic.Reference.AppPending.Stream) :
      Quic.Reference.AppPending.ready conn (scrub st) = Quic.Reference.AppPending.ready conn st := by
    simp [Quic.Reference.AppPending.ready, Quic.Reference.AppPending.streamControl,
      Quic.Reference.AppPending.retransmit, Quic.Reference.AppPending.finWanted,
      Quic.Reference.AppPending.newBytes, scrub, ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64),
      BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth]
  have scrubPiggyback (st : Quic.Reference.AppPending.Stream) :
      Quic.Reference.AppPending.piggyback (scrub st) = Quic.Reference.AppPending.piggyback st := by
    simp [Quic.Reference.AppPending.piggyback, Quic.Reference.AppPending.streamControl,
      Quic.Reference.AppPending.retransmit, Quic.Reference.AppPending.finWanted,
      Quic.Reference.AppPending.newBytes, scrub, ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64),
      BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth]
  simp only [Quic.Reference.AppPending.pending, List.any_map, Function.comp_def,
    scrubReady, scrubPiggyback]

end Quic.AppPending.Baseline
