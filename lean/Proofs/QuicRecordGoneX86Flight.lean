import Proofs.QuicRecordGoneX86DebitRun
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def flightTrace (a : Invocation os) : List Event :=
  inFlightTrace (buffers a) ++
    (if inFlight (arena a a.initial) (req a) then
      debitTrace (buffers a) (connection a) (decide (sent a ≤ due a)) else []) ++
    elicitingTrace (buffers a)

theorem flight_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : Ledger a s 51 (cleared (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry (flightTrace a) s t ∧
      Ledger a t (if eliciting (arena a a.initial) (req a) then 94 else 156)
        (afterFlight (arena a a.initial) (req a)) := by
  obtain ⟨u,test,hu⟩ := inFlight_run e targets h
  by_cases active : inFlight (arena a a.initial) (req a) = true
  · rw [if_pos active] at hu
    obtain ⟨v,run,hv⟩ := debit_run e targets hu
    obtain ⟨t,last,ht⟩ := eliciting_run e targets hv
    rw [flightTrace,afterFlight,if_pos active,if_pos active]
    exact ⟨t,(test.append run).append last,ht⟩
  · rw [if_neg active] at hu
    obtain ⟨t,last,ht⟩ := eliciting_run e targets hu
    rw [flightTrace,afterFlight,if_neg active,if_neg active,List.append_nil]
    exact ⟨t,test.append last,ht⟩

end Quic.RecordGone.X86_64