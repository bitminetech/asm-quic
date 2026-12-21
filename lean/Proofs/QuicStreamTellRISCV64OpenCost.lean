import Proofs.QuicStreamTellCostFive
import Proofs.QuicStreamTellRISCV64OpenRun

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

variable {inner : Load .linuxRV} {mode : OpenMode}

theorem Published.bound {rest : Children RAMMachine} {rs : RoomLog} {xs : StreamLog}
    {ys : ConnHandleLog} {t : RAMMachine}
    (pub : Published l a inner rest mode rs xs ys t) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))))
      (openLog a inner rest mode (readState a.b (bytes a a.initial) a.queue).count rs xs ys) ≤ 160 := by
  have h1 : (openingLog a.b mode).length ≤ 40 := by
    cases mode <;> simp [openingLog,initLog,prepareLog,assignedLog,peerLog]
  have h2 := decisionCost a .opened (actionChildren a (bothChildren a inner rest)) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))) pub.checked
  have h3 := allocateCost a .opened (bothChildren a inner rest) (readState a.b (bytes a a.initial) a.queue).count 40
    (Sum.elim List.length (Sum.elim List.length weight)) pub.costAction
  have h4 := pub.seen.costBound rest weight
  have h5 : (finishOpenLog a.b (readState a.b (bytes a a.initial) a.queue).count).length ≤ 5 := by simp [finishOpenLog]
  exact Nat.le_trans (costFive _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5) (by decide)

end Quic.StreamTell.RISCV64
