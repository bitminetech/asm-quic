import Expected.QuicStreamTellRISCV64AllCalls
import Proofs.QuicStreamTellRISCV64RunNotices
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64Mount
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

theorem creditMasked {cr : CreditLog} (seen : CreditSeen a q state cr) :
    CreditSeen a q.mask state.mask cr := ⟨seen.trace,seen.bound⟩

def closingTrace (a : Invocation) (deps : Dependencies .linuxRV) (q : Request)
    (state : Quic.StreamTell.State) (tx : List Nat) (top : Shape) (log : Registered.Trace) : Prop :=
  ∃ cr, CreditSeen a q state cr ∧ log = creditTrace a deps q state cr ++
    (if willRelease q state then releaseTrace a deps
      (destructorTrace (releaseKey .linuxRV a.b a.calls deps tx state.queue top)) else [])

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
      (destructorTrace (releaseKey .linuxRV a.b a.calls deps tx state.queue top)).length ≤
        destructorBudget a.b tx state.queue) :
    cost Registered.weight log ≤ 117 + destructorBudget a.b tx state.queue := by
  obtain ⟨cr,seen,rfl⟩ := one
  rw [costAppend]
  have first := creditTraceCost seen deps
  split
  · rename_i done
    have last := releaseTraceCost a deps (destructorTrace (releaseKey .linuxRV a.b a.calls deps tx state.queue top))
    have := bound done
    omega
  · change _ + 0 ≤ _
    omega

structure Concluded (a : Invocation) (inner : Load .linuxRV) (deps : Dependencies .linuxRV)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : RAMMachine) (log : Registered.Trace) (t : RAMMachine) (dst : Bytes) : Prop where
  route : Route engine .linuxRV a.b (allCalls a inner deps) log s t
  changes : Closing a.b tx q state (localBytes a.b m) (localBytes a.b dst)
  trace : closingTrace a deps q.mask state.mask tx top log
  bound : cost Registered.weight log ≤ 117 + destructorBudget a.b tx state.queue
  list : PublishedList a.b initial dst start q (finish q state)
  abi : restores a t
  status : HasWord t 10 0
  flag : Flagged .linuxRV a.b dst (bytes a t) (finish q state).freed

end Quic.StreamTell.RISCV64
