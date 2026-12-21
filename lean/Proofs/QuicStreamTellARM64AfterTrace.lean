import Proofs.QuicStreamTellAfterFacts
import Proofs.QuicStreamTellARM64Loop
import Expected.QuicStreamTellARM64AllCalls
import Proofs.QuicStreamTellARM64RunNotices
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64RunClosing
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

def finalTrace (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile) (q : Request)
    (state : Quic.StreamTell.State) (tx : List Nat) (top : Shape) (log : Registered.Trace) :=
  ∃ first : Registered.Trace, ∃ out more, traceNotices a inner (postCalls a deps) q notices state first out more ∧
    if more then ∃ last, closingTrace a deps q out tx top last ∧ log = first ++ last
    else log = first

def flowTrace (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile) (q : Request)
    (state : Quic.StreamTell.State) (tx : List Nat) (top : Shape) (log : Registered.Trace) :=
  ∃ first : Registered.Trace, ∃ out post more, schedule a inner (tailCalls a deps) q state.queue state top first out post more ∧
    if more then ∃ last, finalTrace a inner deps q out tx post last ∧ log = first ++ last
    else log = first

theorem finalPair (same : a.b = other.b) (links : a.calls = other.calls)
    (one : finalTrace a inner deps q state tx top log)
    (two : finalTrace other inner deps q state tx top log') : log = log' := by
  obtain ⟨first,out,more,h,rest⟩ := one
  obtain ⟨first',out',more',h',rest'⟩ := two
  have eq : traceNotices other inner (postCalls other deps) q notices state first' out' more' =
      traceNotices other inner (postCalls a deps) q notices state first' out' more' :=
    sameNoticeCalls (a := other) (inner := inner)
      (run := (postCalls other deps).run) (w := (postCalls other deps).witness)
      (run' := (postCalls a deps).run) (w' := (postCalls a deps).witness)
  obtain ⟨rfl,rfl,rfl⟩ := traceNoticesPair same links h (eq.mp h')
  cases more
  · simp only [Bool.false_eq_true,if_false] at rest rest'
    exact Eq.trans rest rest'.symm
  · simp only [if_true] at rest rest'
    obtain ⟨last,x,rfl⟩ := rest
    obtain ⟨last',y,rfl⟩ := rest'
    rw [closingPair same links x y]

theorem flowPair (same : a.b = other.b) (links : a.calls = other.calls)
    (one : flowTrace a inner deps q state tx top log)
    (two : flowTrace other inner deps q state tx top log') : log = log' := by
  obtain ⟨first,out,post,more,h,rest⟩ := one
  obtain ⟨first',out',post',more',h',rest'⟩ := two
  have eq : schedule other inner (tailCalls other deps) q state.queue state top first' out' post' more' =
      schedule other inner (tailCalls a deps) q state.queue state top first' out' post' more' :=
    sameScheduleCalls (a := other) (inner := inner)
      (run := (tailCalls other deps).run) (w := (tailCalls other deps).witness)
      (run' := (tailCalls a deps).run) (w' := (tailCalls a deps).witness)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := schedulePair same links h (eq.mp h')
  cases more
  · simp only [Bool.false_eq_true,if_false] at rest rest'
    exact Eq.trans rest rest'.symm
  · simp only [if_true] at rest rest'
    obtain ⟨last,x,rfl⟩ := rest
    obtain ⟨last',y,rfl⟩ := rest'
    rw [finalPair same links x y]

structure Returned (a : Invocation os) (initial dst : Bytes) (start : Nat) (q : Request)
    (out : Quic.StreamTell.State) (t : Arm64.State) : Prop where
  list : PublishedList a.b initial dst start q out
  abi : restores a t
  status : reg t 0 = 0
  flag : Flagged os.profile a.b dst (bytes t.mem) out.freed

end Quic.StreamTell.ARM64
