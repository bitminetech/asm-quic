import Proofs.QuicStreamOutRemoveArea
import Proofs.QuicStreamOutRISCV64DeleteLive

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


theorem AtDelete.args (h : AtDelete a m s) (e : Loaded l a) :
    RangesRemove.RISCV64.index (removeContext a s) = 0 ∧ RangesRemove.RISCV64.capacity (removeContext a s) = 4 := by
  have g := e.geometry
  have lo : (cell .linuxRV a.b 112).toNat+8 ≤ 2^64 :=
    h.bank.cellValid g (w := 0) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hi : (cell .linuxRV a.b 112+8).toNat+8 ≤ 2^64 := by
    rw [show cell .linuxRV a.b 112+8 = cell .linuxRV a.b 120 by unfold cell; rw [BitVec.add_assoc]; rfl]
    exact h.bank.cellValid g (w := 4) List.mem_cons_self
  exact ⟨(mappedWord lo rfl).trans h.inputs.1,(mappedWord hi rfl).trans h.inputs.2⟩

theorem AtDelete.count (h : AtDelete a m s) (e : Loaded l a) {q : Quic.StreamOut.State}
    (data : LossImage a.b (wordAt m) q.losses) :
    (RangesRemove.RISCV64.count (removeContext a s)).toNat = q.losses.count := by
  have low := h.bank.lossCount (q := q) e.geometry data
  have small := (listBase a.b).isLt
  rw [RangesRemove.RISCV64.count]
  simp only [bytes,mappedBytesView,if_pos small,BitVec.ofNat_toNat] at low
  change ((mappedBytes (mapping a s) (listBase a.b) 1).zeroExtend 64).toNat = _
  simp [mappedBytes,BitVec.zeroExtend]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  exact low

end Quic.StreamOut.RISCV64
