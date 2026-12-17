import Proofs.QuicOnOpenStreamRISCV64Publish
import Proofs.QuicOnOpenStreamRISCV64Return
import Proofs.QuicOnOpenStreamPublic

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.Slot.Registered (Obs)

def ending (b : Buffers) (x : Input) :=
  match x.opened with
  | some i => successLog b x i
  | none => notificationLog b x ++
      if 24+x.count+40 ≤ b.capacity then (publishLog b x).map Observation.step else []

def plan (a : Invocation) (log : List Observation) :=
  ∃ es, LookupLog a es ∧ log =
    (initialLog a.b a.x es ++ ending a.b a.x) ++ (exitLog a.b).map Observation.step

theorem ending_public {b : Buffers} {x y : Input} (h : Public x y) (ext : x.extent = y.extent) :
    ending b x = ending b y := by
  unfold ending
  rw [← h.choice]
  cases pick : x.opened with
  | some i =>
    simp only [successLog,idsTrace,h.key ext (by simp [pick]) i]
  | none =>
    have eq := h.count (by simp [pick])
    simp only [notificationLog,actionTrace,actionKey,publishLog,recordBase,eq]

theorem paired {d : Invocation} {log log' : List Observation} {l : Load .linuxRV}
    (e : Loaded load a) (f : Loaded l d) (p : plan a log) (q : plan d log')
    (eq : a.b = d.b) (pub : Public a.x d.x) : log = log' := by
  obtain ⟨es,h,rfl⟩ := p
  obtain ⟨fs,k,rfl⟩ := q
  have ext := e.input.extent.symm.trans ((congrArg Buffers.extent eq).trans f.input.extent)
  rw [initial_public h k eq pub,ending_public pub ext,eq]

end Quic.OnOpenStream.RISCV64
