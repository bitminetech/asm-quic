import Proofs.QuicStreamTellCostJoin
import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellARM64ReceiveEntry
import Proofs.QuicStreamTellARM64OpenCost
import Proofs.QuicStreamTellARM64Blocked
import Proofs.QuicStreamTellARM64DeferRun
import Expected.QuicStreamTellARM64AllCalls
import Proofs.QuicStreamTellARM64RunNotices
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64FullTrace
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

variable {other : Invocation os} {log log' : Registered.Trace}

variable {mode : OpenMode}

structure Completed (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile)
    (top : Shape) (mode : OpenMode) (log : Registered.Trace) (t : Arm64.State) (dst : Bytes) : Prop where
  route : Route engine os.profile a.b (allCalls a inner deps) log a.initial t
  changes : ArenaEffect a.b a.tx (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)
    (localBytes a.b (bytes a.initial.mem)) (localBytes a.b dst)
  trace : fullTrace a inner deps (readRequest a.b (bytes a.initial.mem)).mask (readState a.b (bytes a.initial.mem) a.queue).mask a.tx top mode log
  bound : cost Registered.weight log ≤ executionBudget a.b a.tx a.queue
  result : Returned a (bytes a.initial.mem) dst (readState a.b (bytes a.initial.mem) a.queue).count (readRequest a.b (bytes a.initial.mem)) (reference (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) t

def Succeeds (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile)
    (top : Shape) (mode : OpenMode) :=
  ∃ log t dst, Completed a inner deps top mode log t dst

theorem initialBudget (a : Invocation os) : 170 ≤ executionBudget a.b a.tx a.queue := by
  rw [totalBudget];omega

theorem regularCost (a : Invocation os) :
    cost Registered.weight ((regularLog os.profile a.b).map Observation.step) ≤ 170 := by
  rw [costSteps]
  cases os <;> simp [regularLog,guardLog,initLog,prepareLog,ordinaryLog]

theorem blockedCost (inner : Load os.profile) (deps : Dependencies os.profile)
    (mode : OpenMode) (seen : CheckedRoom a .opened rs) :
    cost Registered.weight (blockedLog a mode (afterRoom a inner deps) rs) ≤ 170 := by
  have h1 : (openingLog os.profile a.b mode).length ≤ 40 := by
    cases mode <;> cases os <;> simp [openingLog,initLog,prepareLog,assignedLog,peerLog]
  have h2 := decisionCost a .opened (afterRoom a inner deps) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length Empty.elim))))))) seen
  have h3 := zeroLength (os := os) a.b
  exact Nat.le_trans (costGuard h1 h2 h3) (by decide)

theorem openCost {stream : StreamLog} {conn : ConnHandleLog}
    (pub : Published a inner (postCalls a deps) mode rs stream conn t) :
    cost Registered.weight (List.append (openLog a inner (postCalls a deps) mode (readState a.b (bytes a.initial.mem) a.queue).count rs stream conn)
      ((guardLog a.b).map Observation.step)) ≤ 170 := by
  have h1 := pub.bound (Sum.elim List.length (Sum.elim List.length tailWeight))
  have h2 : (guardLog a.b).length ≤ 10 := by simp [guardLog]
  exact costFollow h1 h2

end Quic.StreamTell.ARM64
