import Proofs.QuicStreamOutRISCV64DeleteMap

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)


open Quic.RangesRemove.RISCV64 (callRAM physicalSpace)

theorem AtDelete.effect (h : AtDelete a m s) (e : Loaded l a) (z : RemoveImage a)
    {q : State} {t : RAMMachine} (data : LossImage a.b (wordAt m) q.losses)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4)
    (mem : t.mem = (callRAM (removeContext a s)).mem) :
    Removed a.b (bytes a s) (bytes a t) := by
  let c := removeContext a s
  have cap : (RangesRemove.RISCV64.capacity c).toNat = 4 := by rw [(h.args e).2];rfl
  have idx : (RangesRemove.RISCV64.index c).toNat = 0 := by rw [(h.args e).1];rfl
  have lin : RangesRemove.RISCV64.LinearState c := by
    constructor
    · rw [cap];exact e.geometry.lossValid
    · rw [cap];exact z.backing
    · rw [cap];exact z.linear
  have result := RangesRemove.RISCV64.byte_bridge c lin
  rw [cap,idx] at result
  have count := h.bank.lossCount (q := q) e.geometry data
  have physicalCount : RangesRemove.count (RangesRemove.RISCV64.bytes s) (baseRAM a) = q.losses.count := by
    unfold RangesRemove.count
    have atZero := physicalRead e z s 0 (by decide)
    simp only [Nat.add_zero] at atZero
    rw [atZero]
    exact count
  intro v
  rw [removeAt count pos fit,rvByte,mappedRead,mem]
  change RangesRemove.RISCV64.bytes (callRAM c) (a.physical v).toNat = _
  rw [result]
  change RangesRemove.byteAfter (RangesRemove.RISCV64.bytes s) (baseRAM a) 0 4 (a.physical v).toNat = _
  simp only [RangesRemove.byteAfter,physicalCount,RangesRemove.status,if_pos (And.intro fit pos),
    if_true,RangesRemove.slotAddress,Nat.mul_zero,Nat.add_zero]
  have same : (a.physical v).toNat = baseRAM a ↔ v.toNat = (listBase a.b).toNat :=
    physicalHit e z v 0 (by decide) (.inl rfl)
  simp only [same,physicalSpan e z v _ fit]
  split
  · rfl
  split
  · next hit =>
      let d := v.toNat - (listBase a.b).toNat
      have hv : v.toNat = (listBase a.b).toNat + d := by unfold d;omega
      have hp := (physicalHit e z v d (by omega) (.inr (by omega))).mpr hv
      rw [hp,hv,Nat.add_assoc,Nat.add_assoc (listBase a.b).toNat]
      exact physicalRead e z s (d+16) (by omega)
  · rw [rvByte];rfl

end Quic.StreamOut.RISCV64
