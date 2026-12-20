import Proofs.QuicOnClientHelloARM64Short
import Proofs.QuicOnClientHelloARM64Session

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

def advanceLog (p : Profile) (b : Buffers) (α : Type) (small : Prop) [Decidable small] :=
  checkedLog p b α ++ (randomLog b).map Observation.step ++
    (if small then [] else (sessionLog b).map Observation.step)

theorem advanceRandom (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (advanceLog os.profile a.b rest.Log (xs.length < 32)) a.initial t ∧
      (if xs.length < 32 then LegacyAt a t xs 1972
       else SessionAt a t (xs.drop 32) (if xs.drop 32 = [] then 1972 else 160)) := by
  obtain ⟨s,init,h⟩ := checkVersion e z rest field
  rw [if_pos rfl] at h
  obtain ⟨u,run,result⟩ := checkRandom e (decodedChildren a rest) h
  unfold advanceLog
  by_cases small : xs.length < 32
  · rw [if_pos small] at result
    simp only [if_pos small,List.append_nil]
    exact ⟨_,init.append run,result⟩
  · rw [if_neg small] at result
    obtain ⟨t,path,done⟩ := checkSession e (decodedChildren a rest) result (Nat.le_of_not_lt small)
    simp only [if_neg small]
    exact ⟨_,(init.append run).append path,done⟩

def truncatedLog (p : Profile) (b : Buffers) (α : Type) (small : Prop) [Decidable small] :=
  advanceLog p b α small ++ (decodeErrorLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem truncatedRun (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (bad : xs.length ≤ 32) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest) (truncatedLog os.profile a.b rest.Log (xs.length < 32)) a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨s,init,head⟩ := advanceRandom e z rest field
  have errAt : ExitAt a s 1972 ∧ ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
      bytes s.mem v.toNat = bytes a.initial.mem v.toNat := by
    by_cases small : xs.length < 32
    · rw [if_pos small] at head
      exact ⟨head.exit,head.outside⟩
    · rw [if_neg small,if_pos (List.drop_eq_nil_of_le bad)] at head
      exact ⟨head.exit,head.outside⟩
  let c := decodedChildren a rest
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c errAt.1
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,?_,first.1,first.2,abi,result,randomTruncated field bad,?_⟩
  · exact run
  · rw [same,mem]
    exact errAt.2

end Quic.OnClientHello.ARM64
