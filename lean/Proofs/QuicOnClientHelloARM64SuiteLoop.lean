import Proofs.QuicOnClientHelloCiphers
import Proofs.QuicOnClientHelloARM64SuiteMark

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

open Arm64

def suiteVisit (p : Profile) (b : Buffers) (cur : Address) (α : Type) (n : Nat) :=
  (suiteStepLog p b cur α ++ (cipherLog b).map Observation.step) ++
    (if n = 4865 then (markLog b).map Observation.step else [])

theorem suiteIteration (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {hi lo : UInt8} (h : SuiteAt a s cur last (hi::lo::xs) ys mask 312) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (suiteVisit os.profile a.b cur rest.Log (suiteCode hi lo)) s t ∧
      SuiteAt a t (cur+2) last xs ys (markCipher mask (suiteCode hi lo)) 312 := by
  obtain ⟨u,start,loaded,val⟩ := readSuite (n := suiteCode hi lo) e z rest h rfl
  obtain ⟨v,cmp,checked⟩ := compareSuite e (decodedChildren a rest) loaded val (suiteCodeBound hi lo)
  unfold suiteVisit markCipher
  by_cases found : suiteCode hi lo = 4865
  · rw [if_pos found] at checked
    obtain ⟨t,step,done⟩ := markSuite e (decodedChildren a rest) checked
    rw [if_pos found,if_pos found]
    exact ⟨t,(start.append cmp).append step,done⟩
  · rw [if_neg found] at checked
    rw [if_neg found,if_neg found,List.append_nil]
    exact ⟨v,start.append cmp,checked⟩

def suiteLog (p : Profile) (b : Buffers) (α : Type) :
    Address → Wire → List (Observation (Sum (List Rd16.TraceEvent) α))
  | _, [] => (loopTestLog b).map Observation.step
  | _, [_] => (loopTestLog b).map Observation.step ++ (suiteReadGuardLog b).map Observation.step
  | cur, hi::lo::xs =>
    suiteVisit p b cur α (suiteCode hi lo) ++ suiteLog p b α (cur+2) xs

def SuiteResult (a : Invocation os) (t : Arm64.State)
    (last : Address) (ys : Wire) (mask : Address) : Option (List Nat) → Prop
  | none => ExitAt a t 1972 ∧ ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
      bytes t.mem v.toNat = bytes a.initial.mem v.toNat
  | some vs => SuiteAt a t last last [] ys (cipherMask mask vs) 420

theorem suiteLoop {s : Arm64.State} {cur mask : Address} {xs : Wire}
    (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : SuiteAt a s cur last xs ys mask 312) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (suiteLog os.profile a.b rest.Log cur xs) s t ∧ SuiteResult a t last ys mask (pairs xs) := by
  match xs with
  | [] =>
    obtain ⟨t,run,done⟩ := testSuite e (decodedChildren a rest) h
    rw [if_pos rfl] at done
    have eq : cur = last := BitVec.eq_of_toNat_eq (by simpa using h.window.extent)
    subst cur
    simp only [suiteLog,pairs,SuiteResult]
    exact ⟨t,run,done⟩
  | [hi] =>
    obtain ⟨t,run,done⟩ := oddSuite e (decodedChildren a rest) h
    simp only [suiteLog,pairs,SuiteResult]
    exact ⟨t,run,done.exit,done.outside⟩
  | hi::lo::tail =>
    obtain ⟨u,step,more⟩ := suiteIteration e z rest h
    obtain ⟨t,loop,done⟩ := suiteLoop e z rest more
    rw [suiteLog,pairsCons]
    refine ⟨t,step.append loop,?_⟩
    cases eq : pairs tail with
    | none =>
      rw [eq,SuiteResult] at done
      exact done
    | some vs =>
      rw [eq,SuiteResult] at done
      rw [Option.map_some,SuiteResult,cipherCons]
      exact done
termination_by xs.length
decreasing_by simp; omega

end Quic.OnClientHello.ARM64
