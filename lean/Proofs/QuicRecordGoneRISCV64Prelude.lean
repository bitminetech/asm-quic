import Proofs.QuicRecordGoneRISCV64CountRun
import Proofs.QuicRecordGoneRISCV64Dispatch
import Proofs.QuicRecordGoneRISCV64SafeMore
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {z : Deployment l a}

theorem joined {xs ys : List Event}
    (left : ∀ ev ∈ xs, allowed .linuxRV p ev)
    (right : ∀ ev ∈ ys, allowed .linuxRV p ev) :
    ∀ ev ∈ xs ++ ys, allowed .linuxRV p ev :=
  fun ev hit => (List.mem_append.mp hit).elim (left ev) (right ev)

theorem singleCall (e : Loaded l a) (k : Site) :
    ∀ ev ∈ [callEvent (buffers a) k], allowed .linuxRV (buffers a) ev := by
  simpa only [List.forall_mem_singleton] using callSafe e k

theorem flightSafe (e : Loaded l a) :
    ∀ ev ∈ flightTrace a, allowed .linuxRV (buffers a) ev := by
  refine joined (joined (inFlightTraceSafe e) ?_) (elicitingTraceSafe e)
  split
  · exact debitTraceSafe e _
  · simp

def leadTrace (a : Invocation) :=
  let p := buffers a
  firstTrace p ++ locateTrace p ++ clearTrace p (recordPtr a) ++ flightTrace a

def startLog (a : Invocation) : PrefixLog :=
  let p := buffers a
  if eliciting (arena a a.initial) (req a) then
    .counted (leadTrace a ++ (spaceSetup p ++ [callEvent p .space])) (pnTrace a)
      (countTrace p (countPtr a) (decide (pending a ≠ 0)) ++ initTrace p (recordPtr a))
  else .direct (leadTrace a ++ initTrace p (recordPtr a))

theorem leadSafe (e : Loaded l a) :
    ∀ ev ∈ leadTrace a, allowed .linuxRV (buffers a) ev :=
  joined (joined (joined (firstTraceSafe e) (locateTraceSafe e)) (clearTraceSafe e)) (flightSafe e)

theorem start_run (r : Ready l a z) :
    ∃ t, PrefixRun a z (startLog a) t ∧ Cursor a t 0 160 ∧
      Progress (buffers a).extent (arena a a.initial) (input a) 0 [] (arena a t) := by
  have e := r.loaded
  obtain ⟨s,head,b⟩ := boot e r.scratch
  obtain ⟨u,next,loc⟩ := locate_run e b
  obtain ⟨v,clear,ledger⟩ := clear_run e loc
  obtain ⟨w,flight,h⟩ := flight_run e ledger
  have path : Steps (buffers a).entry (leadTrace a) a.initial w :=
    ((head.append next).append clear).append flight
  have account := account_result a
  unfold startLog
  by_cases mode : eliciting (arena a a.initial) (req a) = true
  · simp only [if_pos mode] at h account ⊢
    obtain ⟨y,call,entered⟩ := space_start e h
    obtain ⟨es,q,run⟩ := entered.total e z.space
    obtain ⟨ev,events,_,_⟩ := run.evidence e entered
    subst es
    obtain ⟨m,count,done⟩ := count_run e (ev.found e entered)
    have ready : Accounted a m := by unfold Accounted; rw [account]; exact done
    obtain ⟨t,last,cursor,view⟩ := init_run e ready
    refine ⟨t,.counted ⟨path.append call,?_⟩ (entered.location e) run ⟨count.append last,?_⟩,
      cursor,.start view⟩
    · exact joined (leadSafe e) (joined (spaceSetupSafe e) (singleCall e .space))
    · exact joined (countTraceSafe e _) (initTraceSafe e)
  · simp only [if_neg mode] at h account ⊢
    have ready : Accounted a w := by unfold Accounted; rw [account]; exact h
    obtain ⟨t,last,cursor,view⟩ := init_run e ready
    exact ⟨t,.direct ⟨path.append last,joined (leadSafe e) (initTraceSafe e)⟩,cursor,.start view⟩

end Quic.RecordGone.RISCV64