import Proofs.QuicRangesRemoveRISCV64Baseline
import Proofs.QuicStreamOutRISCV64DeleteGrant

noncomputable section
namespace Quic.RangesRemove.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesRemove.Registered
open Quic.Put24.Contract (Load)

theorem schedulerTraceDet {c : RunContext} {events : List Event} {s t u : RAMMachine}
    (run : Traced c events s t) (other : Traced c events s u) : t = u := by
  have eq := (traced_steps run).symm.trans (traced_steps other)
  exact (EStateM.Result.ok.inj eq).2

end Quic.RangesRemove.RISCV64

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


open Quic.RangesRemove.RISCV64 (event entryTrace entryPrefix callTrace loopTrace exitTrace)

def deleteLog (a : Invocation) (count : Nat) : RemoveLog :=
  let c := removeContext a a.initial
  (entryPrefix c ++ [event c 12,event c 16]) ++ loopTrace c 0 (count-1) ++ exitTrace c

theorem deleteLog_eq {d : Invocation} (eq : a.b = d.b) (count : Nat) :
    deleteLog a count = deleteLog d count := by
  unfold deleteLog removeContext
  rw [eq]
  rfl

theorem AtDelete.trace (h : AtDelete a m s) (e : Loaded l a) {q : Quic.StreamOut.State}
    (data : LossImage a.b (wordAt m) q.losses) (pos : 0 < q.losses.count)
    (fit : q.losses.count ≤ 4) :
    callTrace (removeContext a s) = deleteLog a q.losses.count := by
  have cap : (RangesRemove.RISCV64.capacity (removeContext a s)).toNat = 4 := by rw [(h.args e).2];rfl
  have idx : (RangesRemove.RISCV64.index (removeContext a s)).toNat = 0 := by rw [(h.args e).1];rfl
  have cnt := h.count (q := q) e data
  simp only [callTrace,entryTrace,cap,idx,cnt,if_pos (And.intro fit pos),if_neg (Nat.not_lt.mpr fit),
    if_neg (Nat.not_le.mpr pos),Nat.sub_zero]
  rfl

theorem deleteLog_bound (a : Invocation) {count : Nat}
    (pos : 0 < count) (fit : count ≤ 4) : (deleteLog a count).length ≤ 50 := by
  have cases : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl

end Quic.StreamOut.RISCV64
