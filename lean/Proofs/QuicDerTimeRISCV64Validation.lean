import Proofs.QuicDerTimeRISCV64Validate

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat}

def validationLog (b : Buffers) (x : Input) (n : Nat) : List Event :=
  yearLog b x n ++ (if bad x n then [] else
    dateLog b x n ++ (if wrongDate x n then [] else clockLog b x n))

theorem validationScope (e : Loaded load a) (n : Nat) :
    Scoped .linuxRV a.b (validationLog a.b a.input n) := by
  refine (yearScope e n).append ?_
  split
  · exact Scoped.empty
  refine (dateScope e n).append ?_
  split
  · exact Scoped.empty
  exact clockScope e n

theorem validationBound (b : Buffers) (x : Input) (n : Nat) :
    cost ((validationLog b x n).map Observation.step) ≤ 41 := by
  have y := yearBound b x n
  have d := dateBound b x n
  have t := clockBound b x n
  rw [cost_steps]
  unfold validationLog
  split
  · rw [List.append_nil];omega
  split <;> simp only [List.append_nil,List.length_append] <;> omega

theorem validate (e : Loaded load a) (sh : Shape a.input n)
    (it : Iteration a s n 6 164) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
        ((validationLog a.b a.input n).map Observation.step) s t ∧
      (if invalid a.input n then Live a t 440 else ClockRegs a t n 294) := by
  obtain ⟨u,r,h⟩ := readCalendarYear e sh it
  have scope := validationScope e n
  unfold validationLog at scope ⊢
  by_cases y : bad a.input n
  · rw [if_pos y] at h scope ⊢
    rw [List.append_nil] at scope ⊢
    simp only [invalid,y,Bool.true_or,if_true]
    exact ⟨u,.block r scope,h⟩
  rw [if_neg y] at h scope ⊢
  obtain ⟨v,k,g⟩ := checkDate e h
  have y' : bad a.input n = false := by simpa using y
  by_cases d : wrongDate a.input n
  · rw [if_pos d] at g scope ⊢
    rw [List.append_nil] at scope ⊢
    simp only [invalid,y',d,Bool.false_or,Bool.true_or,if_true]
    exact ⟨v,.block (r.append k) scope,g⟩
  rw [if_neg d] at g scope ⊢
  have d' : wrongDate a.input n = false := by simpa using d
  obtain ⟨t,l,z⟩ := checkClock e g
  simp only [invalid,y',d',Bool.false_or]
  exact ⟨t,.block (r.append (k.append l)) scope,z⟩

end Quic.DerTime.RISCV64
