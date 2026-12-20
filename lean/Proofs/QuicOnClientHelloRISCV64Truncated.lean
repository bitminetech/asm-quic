import Proofs.QuicOnClientHelloRISCV64Short
import Proofs.QuicOnClientHelloRISCV64Session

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

def advanceLog (b : Buffers) (α : Type) (small : Prop) [Decidable small] :=
  checkedLog b α ++ (randomLog b).map Observation.step ++
    (if small then [] else (sessionLog b).map Observation.step)

theorem advanceRandom (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (advanceLog a.b rest.Log (xs.length < 32)) a.initial t ∧
      (if xs.length < 32 then LegacyAt l a t xs 1412
       else SessionAt l a t (xs.drop 32) (if xs.drop 32 = [] then 1412 else 120)) := by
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

def truncatedLog (b : Buffers) (α : Type) (small : Prop) [Decidable small] :=
  advanceLog b α small ++ (decodeErrorLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem truncatedRun (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (bad : xs.length ≤ 32) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest) (truncatedLog a.b rest.Log (xs.length < 32)) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a a.initial)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  obtain ⟨s,init,head⟩ := advanceRandom e z rest field
  have errAt : ExitAt l a s 1412 ∧ ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
      bytes a s v.toNat = bytes a a.initial v.toNat := by
    by_cases small : xs.length < 32
    · rw [if_pos small] at head
      exact ⟨head.exit,head.outside⟩
    · rw [if_neg small,if_pos (List.drop_eq_nil_of_le bad)] at head
      exact ⟨head.exit,head.outside⟩
  let c := decodedChildren a rest
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c errAt.1
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,?_,first.1,first.2,abi,result,randomTruncated field bad,?_⟩
  · exact run
  · rw [same,mem]
    exact errAt.2

end Quic.OnClientHello.RISCV64
