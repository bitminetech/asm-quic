import Proofs.QuicOnClientHelloARM64SuiteLoop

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

theorem suiteVisitCost {α : Type} (p : Profile) (b : Buffers) (cur : Address) (n : Nat) (count : α → Nat) :
    cost (wordCharge count) (suiteVisit p b cur α n) ≤ 48 := by
  unfold suiteVisit
  split <;>
    simp only [suiteStepLog,fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge] <;>
    exact Nat.le_of_ble_eq_true rfl

theorem suiteLoopCost {α : Type} (p : Profile) (b : Buffers) (cur : Address) (xs : Wire) (count : α → Nat) :
    cost (wordCharge count) (suiteLog p b α cur xs) ≤ 24*xs.length + 2 := by
  match xs with
  | [] => rw [suiteLog,costSteps]; exact Nat.le_of_ble_eq_true rfl
  | [_] => rw [suiteLog,costAppend,costSteps,costSteps]; exact Nat.le_of_ble_eq_true rfl
  | hi::lo::tail =>
    rw [suiteLog,costAppend,List.length_cons,List.length_cons]
    have := suiteVisitCost p b cur (suiteCode hi lo) count
    have := suiteLoopCost p b (cur+2) tail count
    omega
termination_by xs.length
decreasing_by simp; omega

def suitesLog (p : Profile) (b : Buffers) (xs : Wire) (α : Type) :=
  checkedSuiteLog p b α ++ (saveEndLog b).map Observation.step ++
    suiteLog p b (Sum (List Rd8.TraceEvent) α) (b.start+2+32+1+2) xs

theorem scanSuites (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fits : n ≤ body.length) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (suitesLog os.profile a.b (body.take n) rest.Log) a.initial t ∧
      SuiteResult a t (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
        (body.drop n) 0 (pairs (body.take n)) := by
  obtain ⟨s,pre,h,high⟩ := checkSuiteLength e room z y rest field sid size
  rw [if_neg (Nat.not_lt.mpr fits)] at h
  obtain ⟨u,save,ready⟩ := saveSuiteEnd e (decodedChildren a (Octet.decodedChildren a rest)) h high fits
  obtain ⟨t,loop,done⟩ := suiteLoop e z (Octet.decodedChildren a rest) ready
  exact ⟨_,(pre.append save).append loop,done⟩

def oddSuiteListLog (p : Profile) (b : Buffers) (xs : Wire) (α : Type) :=
  suitesLog p b xs α ++ (decodeErrorLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem oddSuiteListRun (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys body : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fits : n ≤ body.length)
    (bad : pairs (body.take n) = none) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) (oddSuiteListLog os.profile a.b (body.take n) rest.Log) a.initial t ∧
      First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨s,init,head⟩ := scanSuites e room z y rest field sid size fits
  rw [bad,SuiteResult] at head
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.1
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,?_,first.1,first.2,abi,result,oddSuiteList field sid size fits bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.2

end Quic.OnClientHello.ARM64
