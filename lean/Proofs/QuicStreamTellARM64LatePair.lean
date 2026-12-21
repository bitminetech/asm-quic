import Proofs.QuicStreamTellCostNotice
import Proofs.QuicStreamTellARM64FinishLate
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

theorem LateSeen.bound (seen : LateSeen a inner f count rs ys)
    (rest : Children Arm64.State) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))) (lateLog a inner rest f count rs ys) ≤ 102 := by
  have h1 := decisionCost a f.site (actionChildren a (bothChildren a inner rest)) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))) seen.checked
  have h2 := allocateCost a f.site (bothChildren a inner rest) count f.size (Sum.elim List.length (Sum.elim List.length weight)) seen.action
  have h3 := streamCost a inner f.site (connChildren a rest) ys (Sum.elim List.length weight) seen.length
  have h4 := lateEndLength a.b count f
  exact Nat.le_trans (costNotice _ _ _ _ _ _ _ h1 h2 h3 h4) (by cases f <;> decide)

variable {other : Invocation os} {rs' : RoomLog} {ys' : StreamLog}

theorem LateSeen.pair (one : LateSeen a inner f count rs ys)
    (two : LateSeen other inner f count rs' ys')
    (same : a.b = other.b) (links : a.calls = other.calls) :
    lateLog a inner rest f count rs ys = lateLog other inner rest f count rs' ys' := by
  obtain ⟨_,_,left⟩ := one.trace
  obtain ⟨_,_,right⟩ := two.trace
  rw [same] at left
  obtain rfl := left.pair right same links
  obtain rfl := one.checked.same two.checked same links
  unfold lateLog lateCalls decisionLog queryLog allocateLog appendLog actionTrace streamLog
  rw [same,links]
  rfl

def lateShortLog (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (f : Late) (rs : RoomLog) :=
  decisionLog a f.site (actionChildren a (bothChildren a inner rest)) rs ++
    (finishZeroLog os.profile a.b).map Observation.step

theorem lateShortBound (seen : CheckedRoom a f.site rs) (inner : Load os.profile)
    (rest : Children Arm64.State) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))) (lateShortLog a inner rest f rs) ≤ 43 := by
  have h1 := decisionCost a f.site (actionChildren a (bothChildren a inner rest)) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))) seen
  exact costSuffix _ _ _ h1 (zeroLength (os := os) a.b)

theorem lateShortPair (one : CheckedRoom a f.site rs) (two : CheckedRoom other f.site rs')
    (same : a.b = other.b) (links : a.calls = other.calls) :
    lateShortLog a inner rest f rs = lateShortLog other inner rest f rs' := by
  obtain rfl := one.same two same links
  unfold lateShortLog decisionLog queryLog
  rw [same]
  rfl

theorem runLateShort (e : Loaded l a) (z : NoticeImages a inner) (rest : Children Arm64.State) (f : Late)
    (act : Active a s (roomStart f.site))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a.initial.mem)).reserve)
    (small : room q state < f.size) :
    ∃ rs t, Route engine os.profile a.b (noticeChildren a inner rest) (lateShortLog a inner rest f rs) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Unchanged os.profile a.b m (bytes t.mem) ∧ CheckedRoom a f.site rs := by
  obtain ⟨rs,u,first,active,stored,checked⟩ := lateRoom e z.room
    (actionChildren a (bothChildren a inner rest)) f act bank ok.list.source reserve
  rw [if_pos small] at active
  obtain ⟨t,last,abi,status,out⟩ := throughZero e (noticeChildren a inner rest) active stored
  exact ⟨rs,t,first.append last,abi,status,out,checked⟩

end Quic.StreamTell.ARM64
