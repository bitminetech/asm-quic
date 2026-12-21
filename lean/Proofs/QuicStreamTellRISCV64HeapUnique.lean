import Expected.QuicStreamTellRISCV64HeapCall
import Proofs.QuicHeapFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem heapUnique {a : Invocation} {s t u : RAMMachine}
    (x : heapRun a s u) (y : heapRun a s t) : u = t := by
  obtain ⟨xs,x,before,hu⟩ := x
  obtain ⟨ys,y,prior,ht⟩ := y
  induction x generalizing ys t with
  | nil =>
    cases y with
    | nil => rfl
    | next _ pc _ _ =>
      exact False.elim (prior _ List.mem_cons_self (Option.some.inj (pc.symm.trans hu)))
  | next _ pc fetch _ ih =>
    cases y with
    | nil => exact False.elim (before _ List.mem_cons_self (Option.some.inj (pc.symm.trans ht)))
    | next _ _ alt tail =>
      have eq := congrArg (fun v => v) (fetch.symm.trans alt)
      dsimp only at eq
      cases eq
      apply ih <;> first
        | assumption
        | exact tail
        | exact fun e h => before e (.tail _ h)
        | exact fun e h => prior e (.tail _ h)

end Quic.StreamTell.RISCV64
