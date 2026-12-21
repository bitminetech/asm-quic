import Proofs.QuicStreamTellDispatch
import Proofs.QuicStreamTellRISCV64Guard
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

abbrev NoticeLog (α : Type) :=
  List (Observation (RoomLog ⊕ ActionLog ⊕ StreamLog ⊕ ConnHandleLog ⊕ α))

def nextCheck : List Late → Nat
  | [] => afterLate .ack
  | f::_ => beforeLate f

def checksInOrder : List Late → Prop
  | [] => True
  | f::fs => afterLate f = nextCheck fs ∧ checksInOrder fs

theorem orderedChecks : checksInOrder notices := ⟨rfl,⟨rfl,⟨rfl,trivial⟩⟩⟩

def traceNotices (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) (q : Request) :
    List Late → Quic.StreamTell.State → NoticeLog rest.Log → Quic.StreamTell.State → Bool → Prop
  | [], state, log, out, more => log = [] ∧ out = state ∧ more = true
  | f::fs, state, log, out, more =>
    let first : NoticeLog rest.Log := (noticeGuardLog a.b (flags state) f).map Observation.step
    if f.bypass q state then
      ∃ tail, log = first ++ tail ∧ traceNotices a inner rest q fs state tail out more
    else if room q state < f.size then
      (∃ rs, CheckedRoom a f.site rs ∧ log = List.append first (lateShortLog a inner rest f rs)) ∧
      out = state ∧ more = false
    else
      ∃ rs ys tail, LateSeen a inner f state.count rs ys ∧
        log = List.append first (List.append (lateLog a inner rest f state.count rs ys) tail) ∧
        traceNotices a inner rest q fs (f.result q state) tail out more

theorem traceNoticesPair {other : Invocation} {log log' : NoticeLog rest.Log}
    {out out' : Quic.StreamTell.State} {more more' : Bool} {fs : List Late}
    (same : a.b = other.b) (links : a.calls = other.calls)
    (one : traceNotices a inner rest q fs state log out more)
    (two : traceNotices other inner rest q fs state log' out' more') :
    log = log' ∧ out = out' ∧ more = more' := by
  induction fs generalizing state log log' with
  | nil =>
    rw [traceNotices] at one two
    obtain ⟨rfl,rfl,rfl⟩ := one
    obtain ⟨rfl,rfl,rfl⟩ := two
    exact ⟨rfl,rfl,rfl⟩
  | cons f fs ih =>
    rw [traceNotices] at one two
    by_cases h : f.bypass q state = true
    · rw [if_pos h] at one two
      obtain ⟨tail,rfl,last⟩ := one
      obtain ⟨tail',rfl,last'⟩ := two
      obtain ⟨rfl,rfl,rfl⟩ := ih last last'
      rw [same]
      exact ⟨rfl,rfl,rfl⟩
    rw [if_neg h] at one two
    by_cases small : room q state < f.size
    · rw [if_pos small] at one two
      obtain ⟨⟨rs,seen,rfl⟩,rfl,rfl⟩ := one
      obtain ⟨⟨rs',seen',rfl⟩,rfl,rfl⟩ := two
      rw [same,lateShortPair (inner := inner) (rest := rest) (f := f) seen seen' same links]
      exact ⟨rfl,rfl,rfl⟩
    rw [if_neg small] at one two
    obtain ⟨rs,ys,tail,seen,rfl,last⟩ := one
    obtain ⟨rs',ys',tail',seen',rfl,last'⟩ := two
    obtain ⟨rfl,rfl,rfl⟩ := ih last last'
    rw [same,seen.pair (rest := rest) seen' same links]
    exact ⟨rfl,rfl,rfl⟩

end Quic.StreamTell.RISCV64
