import Expected.QuicStreamTellRISCV64Machine
import Proofs.QuicStreamTellClaim
import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellRISCV64ReceiveEntry
import Proofs.QuicStreamTellRISCV64OpenCost
import Proofs.QuicStreamTellRISCV64Blocked
import Proofs.QuicStreamTellRISCV64DeferRun
import Expected.QuicStreamTellRISCV64AllCalls
import Proofs.QuicStreamTellRISCV64RunNotices
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64Complete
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

variable {dst : Bytes}

theorem Completed.first (done : Completed a inner deps top mode log t dst) (e : Loaded l a) :
    First engine .linuxRV a.b (allCalls a inner deps) a.initial t ∧
    ∀ u, First engine .linuxRV a.b (allCalls a inner deps) a.initial u → t = u :=
  done.route.complete e.geometry.separate deterministic done.result.abi.1

theorem pairedRuns {v : RAMMachine} {dst' : Bytes} {top' : Shape}
    (same : a.b = other.b) (links : a.calls = other.calls)
    (send : a.tx = other.tx) (heap : top = top')
    (req : (readRequest a.b (bytes a a.initial)).mask = (readRequest other.b (bytes other other.initial)).mask)
    (state : (readState a.b (bytes a a.initial) a.queue).mask = (readState other.b (bytes other other.initial) other.queue).mask)
    (left : Completed a inner deps top (openMode (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)) log t dst)
    (right : Completed other inner deps top' (openMode (readRequest other.b (bytes other other.initial)) (readState other.b (bytes other other.initial) other.queue)) log' v dst') :
    log = log' := by
  have one := left.trace
  rw [modePublic req state,req,state,send,heap] at one
  exact fullPair same links one right.trace

end Quic.StreamTell.RISCV64
