import Expected.QuicStreamTellRISCV64AllCalls
import Proofs.QuicStreamTellRISCV64RunNotices
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64RunRelease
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

theorem Images.receive (z : Images a inner deps) : ReceiveImages a inner :=
  ⟨⟨z.room,z.action,z.stream,z.connection⟩,z.copy,z.heap⟩

theorem sameScheduleCalls {α : Type}
    {run run' : Callee → RAMMachine → RAMMachine → Prop}
    {w w' : Callee → RAMMachine → RAMMachine → α → Prop}
    {log : ReceiveLog α} {out : Quic.StreamTell.State} {post : Shape} {more : Bool} :
    schedule a inner ⟨α,run,w⟩ q xs state top log out post more =
    schedule a inner ⟨α,run',w'⟩ q xs state top log out post more := by
  induction xs generalizing state top log with
  | nil => rw [schedule,schedule]
  | cons x xs ih => rw [schedule,schedule];simp only [ih];rfl

theorem sameNoticeCalls {α : Type}
    {run run' : Callee → RAMMachine → RAMMachine → Prop}
    {w w' : Callee → RAMMachine → RAMMachine → α → Prop}
    {log : NoticeLog α} {out : Quic.StreamTell.State} {more : Bool} {fs : List Late} :
    traceNotices a inner ⟨α,run,w⟩ q fs state log out more =
    traceNotices a inner ⟨α,run',w'⟩ q fs state log out more := by
  induction fs generalizing state log with
  | nil => rw [traceNotices,traceNotices]
  | cons j fs ih => rw [traceNotices,traceNotices];simp only [ih];rfl

end Quic.StreamTell.RISCV64
