import Proofs.QuicOnEEARM64Reject

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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

def beginLog (p : Profile) (b : Buffers) (α : Type) :=
  checkedLog p b α ++ (setupLog b).map Observation.step

theorem beginScan (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {xs : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (xs.length,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (beginLog os.profile a.b rest.Log) a.initial t ∧
      LoopAt a t 132 (a.b.start+2) xs {} a.b.start := by
  obtain ⟨s,init,h⟩ := checkBlock e z rest field
  rw [if_pos rfl] at h
  obtain ⟨t,run,done⟩ := setup e (decodedChildren a rest) h
  exact ⟨_,init.append run,done⟩

def emptyLog (p : Profile) (b : Buffers) (α : Type) :=
  beginLog p b α ++ (noProtocolLog p b).map Observation.step

theorem emptyRun (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (0,[])) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (emptyLog os.profile a.b rest.Log) a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      Rejected a t noALPN ∧
      ∀ ctx prior, reference ctx prior (incomingWire a.b (bytes a.initial.mem)) = (noALPN,prior) := by
  obtain ⟨s,start,h⟩ := beginScan e z rest (xs := []) field
  obtain ⟨t,finish,rejected⟩ := noProtocol e (decodedChildren a rest) h rfl
  have run := start.append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some rejected.abi.1)
  refine ⟨_,run,first.1,first.2,rejected,?_⟩
  intro ctx prior
  rw [reference,parameters,field]
  rfl

end Quic.OnEE.ARM64
