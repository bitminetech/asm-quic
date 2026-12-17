import Proofs.QuicOnOpenStreamARM64Publish
import Proofs.QuicOnOpenStreamARM64Return
import Proofs.QuicOnOpenStreamPublic

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.Slot.Registered (Obs)

def ending (b : Buffers) (x : Input) (os : OS) :=
  match x.opened with
  | some i => successLog b x i os
  | none => notificationLog b x os ++
      if 24+x.count+40 ≤ b.capacity then (publishLog b x).map Observation.step else []

def plan (a : Invocation os) (log : List Observation) :=
  ∃ es, LookupLog a es ∧ log =
    (initialLog a.b a.x es os ++ ending a.b a.x os) ++ (exitLog a.b).map Observation.step

theorem ending_public {b : Buffers} {x y : Input} (os : OS) (h : Public x y) (ext : x.extent = y.extent) :
    ending b x os = ending b y os := by
  unfold ending
  rw [← h.choice]
  cases pick : x.opened with
  | some i =>
    simp only [successLog,idsTrace,h.key ext (by simp [pick]) i]
  | none =>
    have eq := h.count (by simp [pick])
    simp only [notificationLog,actionTrace,actionKey,publishLog,recordBase,eq]

theorem paired {d : Invocation os} {log log' : List Observation} {l : Load os.profile}
    (e : Loaded load a) (f : Loaded l d) (p : plan a log) (q : plan d log')
    (eq : a.b = d.b) (pub : Public a.x d.x) : log = log' := by
  obtain ⟨es,h,rfl⟩ := p
  obtain ⟨fs,k,rfl⟩ := q
  have ext := e.input.extent.symm.trans ((congrArg Buffers.extent eq).trans f.input.extent)
  rw [initial_public h k eq pub,ending_public os pub ext,eq]

end Quic.OnOpenStream.ARM64
