import Expected.QuicStreamTellARM64AllCalls
import Proofs.QuicStreamTellARM64RunNotices
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64Mount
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

theorem creditMasked {cr : CreditLog} (seen : CreditSeen a q state cr) :
    CreditSeen a q.mask state.mask cr := ⟨seen.trace,seen.bound⟩

def closingTrace (a : Invocation os) (deps : Dependencies os.profile) (q : Request)
    (state : Quic.StreamTell.State) (tx : List Nat) (top : Shape) (log : Registered.Trace) : Prop :=
  ∃ cr, CreditSeen a q state cr ∧ log = creditTrace a deps q state cr ++
    (if willRelease q state then releaseTrace a deps
      (destructorTrace (releaseKey os.profile a.b a.calls deps tx state.queue top)) else [])

theorem closingPair (same : a.b = other.b) (links : a.calls = other.calls)
    (one : closingTrace a deps q state tx top log)
    (two : closingTrace other deps q state tx top log') : log = log' := by
  obtain ⟨cr,seen,rfl⟩ := one
  obtain ⟨cs,seen',rfl⟩ := two
  obtain rfl := seen.pair seen' same links rfl rfl
  have eq : creditTrace a deps q state cr = creditTrace other deps q state cr := by
    unfold creditTrace finishLog updateLog creditLog
    rw [same];rfl
  rw [eq]
  unfold releaseTrace retirementLog
  rw [same,links]
  rfl

theorem closingCost (one : closingTrace a deps q state tx top log)
    (bound : willRelease q state = true →
      (destructorTrace (releaseKey os.profile a.b a.calls deps tx state.queue top)).length ≤
        destructorBudget a.b tx state.queue) :
    cost Registered.weight log ≤ 117 + destructorBudget a.b tx state.queue := by
  obtain ⟨cr,seen,rfl⟩ := one
  rw [costAppend]
  have first := creditTraceCost seen deps
  split
  · rename_i done
    have last := releaseTraceCost a deps (destructorTrace (releaseKey os.profile a.b a.calls deps tx state.queue top))
    have := bound done
    omega
  · change _ + 0 ≤ _
    omega

structure Concluded (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : Arm64.State) (log : Registered.Trace) (t : Arm64.State) (dst : Bytes) : Prop where
  route : Route engine os.profile a.b (allCalls a inner deps) log s t
  changes : Closing a.b tx q state (localBytes a.b m) (localBytes a.b dst)
  trace : closingTrace a deps q.mask state.mask tx top log
  bound : cost Registered.weight log ≤ 117 + destructorBudget a.b tx state.queue
  list : PublishedList a.b initial dst start q (finish q state)
  abi : restores a t
  status : reg t 0 = 0
  flag : Flagged os.profile a.b dst (bytes t.mem) (finish q state).freed

end Quic.StreamTell.ARM64
