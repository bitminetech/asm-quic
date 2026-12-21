import Expected.QuicStreamTellRISCV64AllCalls
import Proofs.QuicStreamTellRISCV64RunNotices
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64RunFinal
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

structure FlowRun (a : Invocation) (inner : Load .linuxRV) (deps : Dependencies .linuxRV)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : RAMMachine) (log : Registered.Trace) (t : RAMMachine) (dst : Bytes) : Prop where
  route : Route engine .linuxRV a.b (allCalls a inner deps) log s t
  changes : FlowChanges a.b tx q state (localBytes a.b m) (localBytes a.b dst)
  trace : flowTrace a inner deps q.mask state.mask tx top log
  bound : cost Registered.weight log ≤ allowance state.queue + tailBudget a.b tx state.queue
  result : Returned a initial dst start q (receive q state state.queue) t

theorem runFlow (e : Loaded l a) (z : Images a inner deps)
    (act : Active l a s receivePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) (live : state.freed = false)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve) :
    ∃ log t dst, FlowRun a inner deps initial m start q state tx top s log t dst := by
  obtain ⟨first,u,mid,out,post,more,one⟩ :=
    runReceive e z.receive (tailCalls a deps) act bank ok reserve rfl
  have bound : cost Registered.weight first ≤ allowance state.queue :=
    one.bound tailWeight
  obtain ⟨queue,keep⟩ := one.changes.queueLive
  have openSlot := keep.trans live
  have eq := one.changes.result
  by_cases yes : more = true
  · obtain ⟨next,after,ready⟩ := one.continueAt yes
    obtain ⟨last,t,dst,two⟩ := runFinal e z next after ready openSlot reserve
    rw [if_pos yes] at eq
    refine ⟨_,t,dst,one.route.append two.route,?_,?_,?_,?_⟩
    · exact ⟨_,_,_,one.changes,by rw [if_pos yes];exact two.changes⟩
    · refine ⟨_,_,_,_,one.trace,?_⟩
      rw [if_pos yes]
      exact ⟨last,two.trace,rfl⟩
    · have h := two.bound
      erw [costAppend]
      exact Nat.add_le_add bound (Nat.le_trans h (by unfold tailBudget destructorBudget;omega))
    · rw [eq]
      exact two.result
  · have no := Bool.eq_false_iff.mpr yes
    obtain ⟨abi,status,unchanged,lst,_⟩ := one.stopAt no
    rw [if_neg yes] at eq
    refine ⟨first,u,mid,one.route,?_,?_,?_,?_⟩
    · exact ⟨_,_,_,one.changes,by rw [if_neg yes]⟩
    · exact ⟨_,_,_,_,one.trace,by rw [if_neg yes]⟩
    · exact Nat.le_trans bound (Nat.le_add_right _ _)
    · rw [eq]
      refine ⟨lst,abi,status,?_⟩
      rw [openSlot];exact unchanged.flagged

end Quic.StreamTell.RISCV64
