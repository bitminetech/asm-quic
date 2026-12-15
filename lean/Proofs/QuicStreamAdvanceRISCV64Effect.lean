import Proofs.QuicStreamAdvanceRelocation
import Proofs.QuicStreamAdvanceRISCV64Invocation
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


theorem tableInjective (e : Loaded l a) {i : Nat} (bound : i < 104) (v : Address)
    (same : a.physical (listAddress a + BitVec.ofNat 64 i) = a.physical v) :
    listAddress a + BitVec.ofNat 64 i = v := by
  let b := listAddress a
  let j := 8 * (i / 8)
  have fit : j + 8 ≤ 104 := by unfold j; omega
  have top : b.toNat + 104 ≤ 2^64 := list_valid e.geometry (tableFit a)
  have start : b.toNat % 8 = 0 := (list_store e).1.2.1
  have lane : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have sub : inside (buffers a).stateRegion b 104 := list_inside e.geometry (tableFit a)
  have w : canWrite (buffers a) (b + BitVec.ofNat 64 j) 8 := by
    refine ⟨Or.inr rfl,?_,Or.inl ?_⟩
    · rw [lane];unfold j;omega
    · unfold inside at *
      omega
  have plus : b + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j + BitVec.ofNat 64 (i % 8) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show j + i % 8 = i by unfold j;omega]
  rw [← show b = listAddress a from rfl,plus] at same ⊢
  exact e.writeInjective _ v _ w _ (Nat.mod_lt _ (by decide)) same

open Quic.RangesRemove.RISCV64 (physicalSpace callRAM byte_bridge LinearState)

theorem tableView (e : Loaded l a) (srv : Services a d) (s : RAMMachine)
    (i : Nat) (bound : i < 104) :
    bytes a s ((listAddress a).toNat + i) =
      Quic.RangesRemove.RISCV64.bytes s ((a.physical (listAddress a)).toNat + i) := by
  have virt : (listAddress a).toNat + 104 ≤ 2^64 := list_valid e.geometry (tableFit a)
  have phys := srv.physicalFits
  unfold bytes mappedBytesView mappedRead Quic.RangesRemove.RISCV64.bytes
  rw [if_pos (by omega),BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,srv.linear i bound,BitVec.toNat_add,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]

theorem tableResult (e : Loaded l a) (srv : Services a d) {t : RAMMachine}
    (mem : t.mem = (callRAM (removeContext a d s)).mem)
    (linear : LinearState (removeContext a d s))
    (cap : (R.capacity (removeContext a d s)).toNat = 6)
    (idx : (R.index (removeContext a d s)).toNat = 0) :
    bytes a t = RangesRemove.byteAfter (bytes a s) (listAddress a).toNat 0 6 := by
  let b := listAddress a
  have eq := byte_bridge _ linear
  rw [cap,idx] at eq
  have phys : Quic.RangesRemove.RISCV64.bytes t = RangesRemove.byteAfter
      (Quic.RangesRemove.RISCV64.bytes s) (a.physical b).toNat 0 6 := by
    have same : Quic.RangesRemove.RISCV64.bytes t =
        Quic.RangesRemove.RISCV64.bytes (callRAM (removeContext a d s)) := by
      unfold Quic.RangesRemove.RISCV64.bytes;rw [mem]
    exact same.trans eq
  funext q
  by_cases hit : b.toNat ≤ q ∧ q < b.toNat + 104
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hit.1
    have bound : i < 104 := by omega
    rw [tableView e srv t _ bound,phys]
    exact (removeWithin (tableView e srv s) bound).symm
  rw [removeOutside _ hit]
  by_cases small : q < 2^64
  · let v := BitVec.ofNat 64 q
    have outside : ¬ ((a.physical b).toNat ≤ (a.physical v).toNat ∧
        (a.physical v).toNat < (a.physical b).toNat + 104) := by
      intro h
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h.1
      have bound : i < 104 := by omega
      have same : a.physical (b + BitVec.ofNat 64 i) = a.physical v := by
        rw [srv.linear i bound]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
          ← hi,Nat.mod_eq_of_lt (a.physical v).isLt]
      have virtual := congrArg BitVec.toNat (tableInjective e bound v same)
      have endFit : b.toNat + 104 ≤ 2^64 := list_valid e.geometry (tableFit a)
      change (b + BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 q).toNat at virtual
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt small,
        Nat.mod_eq_of_lt (by omega)] at virtual
      omega
    unfold bytes mappedBytesView
    rw [if_pos small,if_pos small]
    change Quic.RangesRemove.RISCV64.bytes t (a.physical v).toNat =
      Quic.RangesRemove.RISCV64.bytes s (a.physical v).toNat
    rw [phys,removeOutside _ outside]
  · simp [bytes,mappedBytesView,small]

end Quic.StreamAdvance.RISCV64
