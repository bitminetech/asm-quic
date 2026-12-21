import Expected.QuicStreamTellARM64AllCalls
import Proofs.QuicStreamTellARM64RunNotices
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64AfterTrace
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

structure FinalRun (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : Arm64.State) (log : Registered.Trace) (t : Arm64.State) (dst : Bytes) : Prop where
  route : Route engine os.profile a.b (allCalls a inner deps) log s t
  changes : FinalChanges a.b tx q state (localBytes a.b m) (localBytes a.b dst)
  trace : finalTrace a inner deps q.mask state.mask tx top log
  bound : cost Registered.weight log ≤ tailBudget a.b tx state.queue
  result : Returned a initial dst start q (finalSize q state) t

theorem runFinal (e : Loaded l a) (z : Images a inner deps)
    (act : Active a s finalPC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) (live : state.freed = false)
    (reserve : q.reserve = (readRequest a.b (bytes a.initial.mem)).reserve) :
    ∃ log t dst, FinalRun a inner deps initial m start q state tx top s log t dst := by
  obtain ⟨first,u,mid,out,more,one⟩ :=
    runNotices e z.receive.notice (postCalls a deps) notices orderedChecks act bank ok reserve
  have bound : cost Registered.weight first ≤ 336 :=
    one.bound (Sum.elim List.length (Sum.elim List.length tailWeight))
  obtain ⟨queue,keep⟩ := one.changes.queueLive
  have openSlot := keep.trans live
  have eq := one.changes.result
  by_cases yes : more = true
  · obtain ⟨next,after⟩ := one.continueAt yes
    obtain ⟨last,t,dst,two⟩ := runClosing e z next after one.ready openSlot
    rw [if_pos yes] at eq
    refine ⟨_,t,dst,one.route.append two.route,?_,?_,?_,?_⟩
    · exact ⟨_,_,_,one.changes,by rw [if_pos yes];exact two.changes⟩
    · refine ⟨_,_,_,one.trace,?_⟩
      rw [if_pos yes]
      exact ⟨last,two.trace,rfl⟩
    · have h := two.bound
      erw [costAppend]
      rw [queue] at h
      unfold tailBudget
      exact Nat.le_trans (Nat.add_le_add bound h) (by omega)
    · rw [eq]
      exact ⟨two.list,two.abi,two.status,two.flag⟩
  · have no := Bool.eq_false_iff.mpr yes
    obtain ⟨abi,status,unchanged⟩ := one.stopAt no
    rw [if_neg yes] at eq
    refine ⟨first,u,mid,one.route,?_,?_,?_,?_⟩
    · exact ⟨_,_,_,one.changes,by rw [if_neg yes]⟩
    · exact ⟨_,_,_,one.trace,by rw [if_neg yes]⟩
    · unfold tailBudget;omega
    · rw [eq]
      refine ⟨one.ready.list,abi,status,?_⟩
      rw [openSlot];exact unchanged.flagged

end Quic.StreamTell.ARM64
