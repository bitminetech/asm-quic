import Proofs.QuicOnEERISCV64Reject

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

def beginLog (b : Buffers) (α : Type) :=
  checkedLog b α ++ (setupLog b).map Observation.step

theorem beginScan (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (xs.length,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (beginLog a.b rest.Log) a.initial t ∧
      LoopAt l a t 96 (a.b.start+2) xs {} a.b.start := by
  obtain ⟨s,init,h⟩ := checkBlock e z rest field
  rw [if_pos rfl] at h
  obtain ⟨t,run,done⟩ := setup e (decodedChildren a rest) h
  exact ⟨_,init.append run,done⟩

def emptyLog (b : Buffers) (α : Type) :=
  beginLog b α ++ (noProtocolLog b).map Observation.step

theorem emptyRun (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (0,[])) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (emptyLog a.b rest.Log) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      Rejected a t noALPN ∧
      ∀ ctx prior, reference ctx prior (incomingWire a.b (bytes a a.initial)) = (noALPN,prior) := by
  obtain ⟨s,start,h⟩ := beginScan e z rest (xs := []) field
  obtain ⟨t,finish,rejected⟩ := noProtocol e (decodedChildren a rest) h rfl
  have run := start.append finish
  have first := run.complete e.geometry.separate deterministic rejected.abi.1
  refine ⟨_,run,first.1,first.2,rejected,?_⟩
  intro ctx prior
  rw [reference,parameters,field]
  rfl

end Quic.OnEE.RISCV64
