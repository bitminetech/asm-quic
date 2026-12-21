import Expected.QuicStreamTellX86HeapCall
import Proofs.QuicHeapFreeX86Fetch

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem heapUnique {os : OS} {a : Invocation os} {s t u : Cpu}
    (x : heapRun a s u) (y : heapRun a s t) : u = t := by
  obtain ⟨xs,x,before,hu⟩ := x
  obtain ⟨ys,y,prior,ht⟩ := y
  induction x generalizing ys t with
  | nil =>
    cases y with
    | nil => rfl
    | next _ pc _ _ _ =>
      exact False.elim (prior _ List.mem_cons_self (pc.symm.trans hu))
  | next _ pc _ fetch _ ih =>
    cases y with
    | nil => exact False.elim (before _ List.mem_cons_self (pc.symm.trans ht))
    | next _ _ _ alt tail =>
      cases Option.some.inj (fetch.symm.trans alt)
      apply ih <;> first
        | assumption
        | exact tail
        | exact fun e h => before e (.tail _ h)
        | exact fun e h => prior e (.tail _ h)

end Quic.StreamTell.X86_64
