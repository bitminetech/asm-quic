import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellARM64ReceiveEntry
import Proofs.QuicStreamTellARM64OpenCost
import Proofs.QuicStreamTellARM64Blocked
import Proofs.QuicStreamTellARM64DeferRun
import Expected.QuicStreamTellARM64AllCalls
import Proofs.QuicStreamTellARM64RunNotices
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64RunFlow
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

variable {mode : OpenMode}

abbrev afterRoom (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile) :=
  actionChildren a (bothChildren a inner (postCalls a deps))

def fullTrace (a : Invocation os) (inner : Load os.profile) (deps : Dependencies os.profile) (q : Request)
    (state : Quic.StreamTell.State) (tx : List Nat) (top : Shape) (mode : OpenMode)
    (log : Registered.Trace) : Prop :=
  if mode = .ordinary then
    ∃ tail, flowTrace a inner deps q state tx top tail ∧
      log = (regularLog os.profile a.b).map Observation.step ++ tail
  else if mode = .waitID then log = (deferredEvents os.profile a.b).map Observation.step
  else if room q state < 40 then
    ∃ rs, CheckedRoom a .opened rs ∧ log = blockedLog a mode (afterRoom a inner deps) rs
  else
    ∃ rs stream conn tail, CheckedRoom a .opened rs ∧
      BothSeen a inner (actionRecord a.b state.count) stream conn ∧
      flowTrace a inner deps q (afterOpen q state) tx top tail ∧
      log = List.append (List.append (openLog a inner (postCalls a deps) mode state.count rs stream conn)
        ((guardLog a.b).map Observation.step)) tail

theorem fullPair (same : a.b = other.b) (links : a.calls = other.calls)
    (one : fullTrace a inner deps q state tx top mode log)
    (two : fullTrace other inner deps q state tx top mode log') : log = log' := by
  unfold fullTrace at one two
  split at one <;> rename_i ordinary
  · rw [if_pos ordinary] at two
    obtain ⟨first,x,rfl⟩ := one
    obtain ⟨last,y,rfl⟩ := two
    rw [flowPair same links x y,same]
  rw [if_neg ordinary] at two
  split at one <;> rename_i wait
  · rw [if_pos wait] at two
    rw [one,two,same]
  rw [if_neg wait] at two
  split at one <;> rename_i small
  · rw [if_pos small] at two
    obtain ⟨rs,checked,rfl⟩ := one
    obtain ⟨rs',checked',rfl⟩ := two
    obtain rfl := checked.same checked' same links
    unfold blockedLog decisionLog queryLog
    rw [same];rfl
  rw [if_neg small] at two
  obtain ⟨rs,xs,ys,first,checked,seen,x,rfl⟩ := one
  obtain ⟨rs',xs',ys',last,checked',seen',y,rfl⟩ := two
  obtain rfl := checked.same checked' same links
  rw [same] at seen
  obtain ⟨rfl,rfl⟩ := seen.pair seen' same links
  rw [flowPair same links x y,openLogSame (postCalls a deps) mode _ _ _ _ same links,same]
  rfl

end Quic.StreamTell.ARM64
