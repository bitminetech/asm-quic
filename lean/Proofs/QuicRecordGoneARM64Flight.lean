import Proofs.QuicRecordGoneARM64DebitRun
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def flightTrace (a : Invocation os) : List Event :=
  inFlightTrace (buffers a) ++
    (if inFlight (arena a a.initial) (req a) then
      debitTrace (buffers a) (connection a) else []) ++
    elicitingTrace (buffers a)

theorem flight_run (e : Loaded l a)
    (h : Ledger a s 60 (cleared (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry (flightTrace a) s t ∧
      Ledger a t (if eliciting (arena a a.initial) (req a) then 96 else 140)
        (afterFlight (arena a a.initial) (req a)) := by
  obtain ⟨u,test,hu⟩ := inFlight_run e h
  by_cases active : inFlight (arena a a.initial) (req a) = true
  · rw [if_pos active] at hu
    obtain ⟨v,run,hv⟩ := debit_run e hu
    obtain ⟨t,last,ht⟩ := eliciting_run e hv
    rw [flightTrace,afterFlight,if_pos active,if_pos active]
    exact ⟨t,(test.append run).append last,ht⟩
  · rw [if_neg active] at hu
    obtain ⟨t,last,ht⟩ := eliciting_run e hu
    rw [flightTrace,afterFlight,if_neg active,if_neg active,List.append_nil]
    exact ⟨t,test.append last,ht⟩

end Quic.RecordGone.ARM64