import Proofs.QuicStreamTellCostNotice
import Proofs.QuicStreamTellRISCV64FinishLate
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

theorem LateSeen.bound (seen : LateSeen a inner f count rs ys)
    (rest : Children RAMMachine) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))) (lateLog a inner rest f count rs ys) ≤ 102 := by
  have h1 := decisionCost a f.site (actionChildren a (bothChildren a inner rest)) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))) seen.checked
  have h2 := allocateCost a f.site (bothChildren a inner rest) count f.size (Sum.elim List.length (Sum.elim List.length weight)) seen.action
  have h3 := streamCost a inner f.site (connChildren a rest) ys (Sum.elim List.length weight) seen.length
  have h4 := lateEndLength a.b count f
  exact Nat.le_trans (costNotice _ _ _ _ _ _ _ h1 h2 h3 h4) (by cases f <;> decide)

variable {other : Invocation} {rs' : RoomLog} {ys' : StreamLog}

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

def lateShortLog (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (f : Late) (rs : RoomLog) :=
  decisionLog a f.site (actionChildren a (bothChildren a inner rest)) rs ++
    (finishZeroLog a.b).map Observation.step

theorem lateShortBound (seen : CheckedRoom a f.site rs) (inner : Load .linuxRV)
    (rest : Children RAMMachine) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))) (lateShortLog a inner rest f rs) ≤ 43 := by
  have h1 := decisionCost a f.site (actionChildren a (bothChildren a inner rest)) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))) seen
  exact costSuffix _ _ _ h1 (zeroLength a.b)

theorem lateShortPair (one : CheckedRoom a f.site rs) (two : CheckedRoom other f.site rs')
    (same : a.b = other.b) (links : a.calls = other.calls) :
    lateShortLog a inner rest f rs = lateShortLog other inner rest f rs' := by
  obtain rfl := one.same two same links
  unfold lateShortLog decisionLog queryLog
  rw [same]
  rfl

theorem runLateShort (e : Loaded l a) (z : NoticeImages a inner) (rest : Children RAMMachine) (f : Late)
    (act : Active l a s (roomStart f.site))
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (small : room q state < f.size) :
    ∃ rs t, Route engine .linuxRV a.b (noticeChildren a inner rest) (lateShortLog a inner rest f rs) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ Unchanged .linuxRV a.b m (bytes a t) ∧ CheckedRoom a f.site rs := by
  obtain ⟨rs,u,first,active,stored,checked⟩ := lateRoom e z.room
    (actionChildren a (bothChildren a inner rest)) f act bank ok.list.source reserve
  rw [if_pos small] at active
  obtain ⟨t,last,abi,status,out⟩ := throughZero e (noticeChildren a inner rest) active stored
  exact ⟨rs,t,first.append last,abi,status,out,checked⟩

end Quic.StreamTell.RISCV64
