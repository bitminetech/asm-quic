import Expected.QuicStreamTellX86Machine
import Proofs.QuicStreamTellClaim
import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellX86ReceiveEntry
import Proofs.QuicStreamTellX86OpenCost
import Proofs.QuicStreamTellX86Blocked
import Proofs.QuicStreamTellX86DeferRun
import Expected.QuicStreamTellX86AllCalls
import Proofs.QuicStreamTellX86RunNotices
import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86Complete
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

variable {other : Invocation os} {log log' : Registered.Trace}

variable {mode : OpenMode}

variable {dst : Bytes}

theorem Completed.first (done : Completed a inner deps top mode log t dst) (e : Loaded l a) :
    First engine os.profile a.b (allCalls a inner deps) a.initial t ∧
    ∀ u, First engine os.profile a.b (allCalls a inner deps) a.initial u → t = u :=
  done.route.complete e.geometry.separate deterministic (congrArg some done.result.abi.1)

theorem pairedRuns {v : Cpu} {dst' : Bytes} {top' : Shape}
    (same : a.b = other.b) (links : a.calls = other.calls)
    (send : a.tx = other.tx) (heap : top = top')
    (req : (readRequest a.b (bytes a.initial.mem)).mask = (readRequest other.b (bytes other.initial.mem)).mask)
    (state : (readState a.b (bytes a.initial.mem) a.queue).mask = (readState other.b (bytes other.initial.mem) other.queue).mask)
    (left : Completed a inner deps top (openMode (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) log t dst)
    (right : Completed other inner deps top' (openMode (readRequest other.b (bytes other.initial.mem)) (readState other.b (bytes other.initial.mem) other.queue)) log' v dst') :
    log = log' := by
  have one := left.trace
  rw [modePublic req state,req,state,send,heap] at one
  exact fullPair same links one right.trace

end Quic.StreamTell.X86_64
