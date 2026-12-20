import Proofs.QuicOnEERISCV64Short
import Proofs.QuicOnEERISCV64BlockCompare

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

def checkedLog (b : Buffers) (α : Type) :=
  blockLog b α ++ (compareLog b).map Observation.step

theorem checkBlock (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (n,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (checkedLog a.b rest.Log) a.initial t ∧
      BlockAt l a t xs (if n = xs.length then 94 else 340) := by
  obtain ⟨s,start,h,value⟩ := blockHeader e z rest field
  obtain ⟨_,_,_,_,bound⟩ := word_read field
  obtain ⟨t,run,done⟩ := compareLength e (decodedChildren a rest) h value bound
  exact ⟨_,start.append run,done⟩

def mismatchLog (b : Buffers) (α : Type) :=
  checkedLog b α ++ (decodeErrorLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem mismatchRun (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (n,xs))
    (bad : n ≠ xs.length) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest) (mismatchLog a.b rest.Log) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 306 ∧
      (∀ ctx prior, reference ctx prior (incomingWire a.b (bytes a a.initial)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  obtain ⟨s,init,head⟩ := checkBlock e z rest field
  rw [if_neg bad] at head
  let c := decodedChildren a rest
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,?_,first.1,first.2,abi,result,badLength field bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

end Quic.OnEE.RISCV64
