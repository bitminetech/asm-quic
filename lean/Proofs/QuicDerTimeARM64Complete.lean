import Proofs.QuicDerTimeBaseline
import Proofs.QuicDerTimeARM64Engine
import Expected.QuicDerTimeARM64Machine
import Proofs.QuicDerTimeARM64Success

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def rejectSteps (b : Buffers) := (rejectLog b).map Observation.step

def checkedSteps (b : Buffers) (x : Input) (n : Nat) (os : OS) :=
  loopLog b x n os ++ ((validationLog b x n).map Observation.step ++
    (if invalid x n then rejectSteps b else (successLog b x n).map Observation.step))

def totalSteps (b : Buffers) (x : Input) (os : OS) :=
  (entryLog b x).map Observation.step ++
    ((if canParse x then checkedSteps b x (yearSize x) os else rejectSteps b) ++ finishLog b)

theorem rejectBound (b : Buffers) : cost (rejectSteps b) ≤ 2 := by
  rw [rejectSteps,cost_steps];exact Nat.le_refl _

theorem checkedBound (b : Buffers) (x : Input) (n : Nat) (os : OS) (sh : Shape x n) :
    cost (checkedSteps b x n os) ≤ 519 := by
  have loop := loopBound b x n os sh
  have val := validationBound b x n
  have success := successBound b x n
  have failure := rejectBound b
  rw [checkedSteps,cost_append,cost_append]
  split <;> omega

theorem totalBound (b : Buffers) (x : Input) (os : OS) : cost (totalSteps b x os) ≤ budget := by
  have start := entryBound b x
  have stop := finishBound b
  rw [totalSteps,cost_append,cost_append]
  unfold budget
  split
  next ok =>
    have := checkedBound b x _ os (parseShape ok)
    omega
  next =>
    have := rejectBound b
    omega

theorem rejectResult (e : Loaded load a) (h : Live a s 536) (eq : reference a.input = reject) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (rejectSteps a.b) s t ∧
      Answer a t (reference a.input) := by
  obtain ⟨t,r,c⟩ := rejectPath e h
  rw [eq]
  exact ⟨t,.block r (rejectScope e),c⟩

theorem fromFields {n : Nat} (e : Loaded load a) (sh : Shape a.input n)
    (it : Iteration a s n 0 116) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (checkedSteps a.b a.input n os) s t ∧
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
    (h : if canParse a.input then Iteration a s (yearSize a.input) 0 116 else Live a s 536) :
    ∃ t, Route engine os.profile a.b (children os a.callee)
      (if canParse a.input then checkedSteps a.b a.input (yearSize a.input) os else rejectSteps a.b)
      s t ∧ Answer a t (reference a.input)
      := by
  by_cases ok : canParse a.input
  · rw [if_pos ok] at h ⊢
    exact fromFields e (parseShape ok) h
  · rw [if_neg ok] at h ⊢
    exact rejectResult e h (malformed ok)

theorem total (e : Loaded load a) :
    ∃ t, Completed (machine os) a t (totalSteps a.b a.input os) := by
  obtain ⟨s,r,h⟩ := enter e
  obtain ⟨u,q,c⟩ := body e h
  obtain ⟨t,k,d,v,w⟩ := finishResult e c
  refine ⟨t,.append r (.append q k),?_,⟨d.status,v,w⟩,?_,d.abi,totalBound _ _ os⟩
  · exact congrArg some d.pc
  · exact d.frame.outside

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply Registered.implements (m := (machine os))
    (fun a es => es = totalSteps a.b a.input os) deterministic
  · intro l a h
    exact ⟨h.geometry,h.source⟩
  · intro l a h
    obtain ⟨t,ok⟩ := total h
    exact ⟨t,_,ok,rfl⟩
  · intro l a es l' d fs _ _ x y pub
    have eq : a.b = d.b ∧ a.input = d.input := pub
    change es = totalSteps a.b a.input os at x
    change fs = totalSteps d.b d.input os at y
    rw [x,y,eq.1,eq.2]

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.DerTime.ARM64
