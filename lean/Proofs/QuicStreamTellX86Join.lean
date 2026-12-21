import Expected.QuicStreamTellX86AllCalls
import Proofs.QuicStreamTellX86RunNotices
import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86RunRelease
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

theorem Images.receive (z : Images a inner deps) : ReceiveImages a inner :=
  ⟨⟨z.room,z.action,z.stream,z.connection⟩,z.copy,z.heap⟩

theorem sameScheduleCalls {α : Type}
    {run run' : Callee → Cpu → Cpu → Prop}
    {w w' : Callee → Cpu → Cpu → α → Prop}
    {log : ReceiveLog α} {out : Quic.StreamTell.State} {post : Shape} {more : Bool} :
    schedule a inner ⟨α,run,w⟩ q xs state top log out post more =
    schedule a inner ⟨α,run',w'⟩ q xs state top log out post more := by
  induction xs generalizing state top log with
  | nil => rw [schedule,schedule]
  | cons x xs ih => rw [schedule,schedule];simp only [ih];rfl

theorem sameNoticeCalls {α : Type}
    {run run' : Callee → Cpu → Cpu → Prop}
    {w w' : Callee → Cpu → Cpu → α → Prop}
    {log : NoticeLog α} {out : Quic.StreamTell.State} {more : Bool} {fs : List Late} :
    traceNotices a inner ⟨α,run,w⟩ q fs state log out more =
    traceNotices a inner ⟨α,run',w'⟩ q fs state log out more := by
  induction fs generalizing state log with
  | nil => rw [traceNotices,traceNotices]
  | cons j fs ih => rw [traceNotices,traceNotices];simp only [ih];rfl

end Quic.StreamTell.X86_64
