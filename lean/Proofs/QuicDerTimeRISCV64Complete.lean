import Proofs.QuicDerTimeBaseline
import Proofs.QuicDerTimeRISCV64Engine
import Expected.QuicDerTimeRISCV64Machine
import Proofs.QuicDerTimeRISCV64Success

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

def rejectSteps (b : Buffers) := (rejectLog b).map Observation.step

def checkedSteps (b : Buffers) (x : Input) (n : Nat) :=
  loopLog b x n ++ ((validationLog b x n).map Observation.step ++
    (if invalid x n then rejectSteps b else (successLog b x n).map Observation.step))

def totalSteps (b : Buffers) (x : Input) :=
  (entryLog b x).map Observation.step ++
    ((if canParse x then checkedSteps b x (yearSize x) else rejectSteps b) ++ finishLog b)

theorem rejectBound (b : Buffers) : cost (rejectSteps b) ≤ 2 := by
  rw [rejectSteps,cost_steps];exact Nat.le_refl _

theorem checkedBound (b : Buffers) (x : Input) (n : Nat) (sh : Shape x n) :
    cost (checkedSteps b x n) ≤ 519 := by
  have loop := loopBound b x n sh
  have val := validationBound b x n
  have success := successBound b x n
  have failure := rejectBound b
  rw [checkedSteps,cost_append,cost_append]
  split <;> omega

theorem totalBound (b : Buffers) (x : Input) : cost (totalSteps b x) ≤ budget := by
  have start := entryBound b x
  have stop := finishBound b
  rw [totalSteps,cost_append,cost_append]
  unfold budget
  split
  next ok =>
    have := checkedBound b x _ (parseShape ok)
    omega
  next =>
    have := rejectBound b
    omega

theorem rejectResult (e : Loaded load a) (h : Live a s 440) (eq : reference a.input = reject) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (rejectSteps a.b) s t ∧
      Answer a t (reference a.input) := by
  obtain ⟨t,r,c⟩ := rejectPath e h
  rw [eq]
  exact ⟨t,.block r (rejectScope e),c⟩

theorem fromFields {n : Nat} (e : Loaded load a) (sh : Shape a.input n)
    (it : Iteration a s n 0 104) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (checkedSteps a.b a.input n) s t ∧
      Answer a t (reference a.input) := by
  obtain ⟨u,r,h⟩ := readFields e sh it
  obtain ⟨v,q,z⟩ := validate e sh h
  unfold checkedSteps
  by_cases err : invalid a.input n
  · rw [if_pos err] at z ⊢
    obtain ⟨t,k,y⟩ := rejectResult e z (by rw [verdict sh,if_pos err])
    exact ⟨t,.append r (.append q k),y⟩
  · rw [if_neg err] at z ⊢
    obtain ⟨t,k,y⟩ := success e sh err z
    exact ⟨t,.append r (.append q k),y⟩

theorem body (e : Loaded load a)
    (h : if canParse a.input then Iteration a s (yearSize a.input) 0 104 else Live a s 440) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
      (if canParse a.input then checkedSteps a.b a.input (yearSize a.input) else rejectSteps a.b)
      s t ∧ Answer a t (reference a.input)
      := by
  by_cases ok : canParse a.input
  · rw [if_pos ok] at h ⊢
    exact fromFields e (parseShape ok) h
  · rw [if_neg ok] at h ⊢
    exact rejectResult e h (malformed ok)

theorem total (e : Loaded load a) :
    ∃ t, Completed machine a t (totalSteps a.b a.input) := by
  obtain ⟨s,r,h⟩ := enter e
  obtain ⟨u,q,c⟩ := body e h
  obtain ⟨t,k,d,v,w⟩ := finishResult e c
  refine ⟨t,.append r (.append q k),?_,⟨d.status,v,w⟩,?_,d.abi,totalBound _ _⟩
  · exact d.pc
  · exact d.frame.2

theorem verified : Equal (requirements machine) := by
  apply Registered.implements (m := machine)
    (fun a es => es = totalSteps a.b a.input) deterministic
  · intro l a h
    exact ⟨h.geometry,h.source⟩
  · intro l a h
    obtain ⟨t,ok⟩ := total h
    exact ⟨t,_,ok,rfl⟩
  · intro l a es l' d fs _ _ x y pub
    have eq : a.b = d.b ∧ a.input = d.input := pub
    change es = totalSteps a.b a.input at x
    change fs = totalSteps d.b d.input at y
    rw [x,y,eq.1,eq.2]

theorem linux_equal : LinuxExpected := verified

end Quic.DerTime.RISCV64
