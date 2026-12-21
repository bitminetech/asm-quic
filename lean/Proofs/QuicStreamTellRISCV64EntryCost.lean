import Proofs.QuicStreamTellCostJoin
import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellRISCV64ReceiveEntry
import Proofs.QuicStreamTellRISCV64OpenCost
import Proofs.QuicStreamTellRISCV64Blocked
import Proofs.QuicStreamTellRISCV64DeferRun
import Expected.QuicStreamTellRISCV64AllCalls
import Proofs.QuicStreamTellRISCV64RunNotices
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64FullTrace
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

variable {other : Invocation} {log log' : Registered.Trace}

variable {mode : OpenMode}

structure Completed (a : Invocation) (inner : Load .linuxRV) (deps : Dependencies .linuxRV)
    (top : Shape) (mode : OpenMode) (log : Registered.Trace) (t : RAMMachine) (dst : Bytes) : Prop where
  route : Route engine .linuxRV a.b (allCalls a inner deps) log a.initial t
  changes : ArenaEffect a.b a.tx (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)
    (localBytes a.b (bytes a a.initial)) (localBytes a.b dst)
  trace : fullTrace a inner deps (readRequest a.b (bytes a a.initial)).mask (readState a.b (bytes a a.initial) a.queue).mask a.tx top mode log
  bound : cost Registered.weight log ≤ executionBudget a.b a.tx a.queue
  result : Returned a (bytes a a.initial) dst (readState a.b (bytes a a.initial) a.queue).count (readRequest a.b (bytes a a.initial)) (reference (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)) t

def Succeeds (a : Invocation) (inner : Load .linuxRV) (deps : Dependencies .linuxRV)
    (top : Shape) (mode : OpenMode) :=
  ∃ log t dst, Completed a inner deps top mode log t dst

theorem initialBudget (a : Invocation) : 170 ≤ executionBudget a.b a.tx a.queue := by
  rw [totalBudget];omega

theorem regularCost (a : Invocation) :
    cost Registered.weight ((regularLog a.b).map Observation.step) ≤ 170 := by
  rw [costSteps]
  simp [regularLog,guardLog,initLog,prepareLog,ordinaryLog]

theorem blockedCost (inner : Load .linuxRV) (deps : Dependencies .linuxRV)
    (mode : OpenMode) (seen : CheckedRoom a .opened rs) :
    cost Registered.weight (blockedLog a mode (afterRoom a inner deps) rs) ≤ 170 := by
  have h1 : (openingLog a.b mode).length ≤ 40 := by
    cases mode <;> simp [openingLog,initLog,prepareLog,assignedLog,peerLog]
  have h2 := decisionCost a .opened (afterRoom a inner deps) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length Empty.elim))))))) seen
  have h3 := zeroLength a.b
  exact Nat.le_trans (costGuard h1 h2 h3) (by decide)

theorem openCost {stream : StreamLog} {conn : ConnHandleLog}
    (pub : Published l a inner (postCalls a deps) mode rs stream conn t) :
    cost Registered.weight (List.append (openLog a inner (postCalls a deps) mode (readState a.b (bytes a a.initial) a.queue).count rs stream conn)
      ((guardLog a.b).map Observation.step)) ≤ 170 := by
  have h1 := pub.bound (Sum.elim List.length (Sum.elim List.length tailWeight))
  have h2 : (guardLog a.b).length ≤ 10 := by simp [guardLog]
  exact costFollow h1 h2

end Quic.StreamTell.RISCV64
