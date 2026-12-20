import Proofs.QuicOnClientHelloCiphers
import Proofs.QuicOnClientHelloRISCV64SuiteMark

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

def suiteVisit (b : Buffers) (cur : Address) (α : Type) (n : Nat) :=
  (suiteStepLog b cur α ++ (cipherLog b).map Observation.step) ++
    (if n = 4865 then (markLog b).map Observation.step else [])

theorem suiteIteration (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {hi lo : UInt8} (h : SuiteAt l a s cur last (hi::lo::xs) ys mask 224) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (suiteVisit a.b cur rest.Log (suiteCode hi lo)) s t ∧
      SuiteAt l a t (cur+2) last xs ys (markCipher mask (suiteCode hi lo)) 224 := by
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

def suiteLog (b : Buffers) (α : Type) :
    Address → Wire → List (Observation (Sum (List Rd16.TraceEvent) α))
  | _, [] => (loopTestLog b).map Observation.step
  | _, [_] => (loopTestLog b).map Observation.step ++ (suiteReadGuardLog b).map Observation.step
  | cur, hi::lo::xs =>
    suiteVisit b cur α (suiteCode hi lo) ++ suiteLog b α (cur+2) xs

def SuiteResult (l : Load .linuxRV) (a : Invocation) (t : RAMMachine)
    (last : Address) (ys : Wire) (mask : Address) : Option (List Nat) → Prop
  | none => ExitAt l a t 1412 ∧ ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
      bytes a t v.toNat = bytes a a.initial v.toNat
  | some vs => SuiteAt l a t last last [] ys (cipherMask mask vs) 300

theorem suiteLoop {s : RAMMachine} {cur mask : Address} {xs : Wire}
    (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : SuiteAt l a s cur last xs ys mask 224) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (suiteLog a.b rest.Log cur xs) s t ∧ SuiteResult l a t last ys mask (pairs xs) := by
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

end Quic.OnClientHello.RISCV64
