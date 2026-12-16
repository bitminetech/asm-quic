import Expected.QuicRecordGonePublic
import Proofs.QuicRecordGoneRISCV64Prelude
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {z : Deployment l a} {i : Nat} {f : FrameCall} {old : List Nat}

def project (a : Invocation) := header (bytes a a.initial) (buffers a)
def projected (a : Invocation) := KeyAt .linuxRV (bytes a a.initial) (buffers a)

inductive Appearance (p : Buffers) (lead : List Event) : FrameKey → FrameLog → Prop where
  | ack {key log} (visible : RefAcked.RISCV64.TraceEvidence key log) :
      Appearance p lead (.ack key) (.ack lead log (resumeTrace p ++ advanceTrace p))
  | loss {key log} (visible : RefLost.RISCV64.TraceEvidence key log) :
      Appearance p lead (.loss key) (.loss lead log (advanceTrace p))

def Shown (a : Invocation) (i : Nat) (log : FrameLog) :=
  ∃ k, projected a i k ∧ Appearance (buffers a) (handlerTrace a) k log

theorem FrameStart.keyAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (idx : (frames a)[i]? = some f) (mode : f.acknowledged = true)
    {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b) :
    projected a i (.ack (RefAcked.Registered.publicKey .linuxRV b.input)) := by
  refine KeyAt.ack (old := old) b.input ?_ ?_ idx mode ?_
  · refine ctx.storage.trans ?_
    unfold ackBuffers ackLayout
    rw [(bound_calls e d).dest,(bound_calls e d).ret]
  · change Progress _ _ _ _ _ (RefAcked.Registered.stateBytes (mappedBytesView b.physical b.initial) (RefAcked.RISCV64.buffers b))
    rw [ctx.storage,ctx.initial,ctx.physical];exact prev
  · change RefAcked.Registered.refOffset (mappedBytesView b.physical b.initial) (RefAcked.RISCV64.buffers b) = _
    rw [ctx.storage,ctx.initial,ctx.physical];exact h.reference e idx

theorem FrameStart.keyLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (idx : (frames a)[i]? = some f) (mode : f.acknowledged = false)
    {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b) :
    projected a i (.loss (RefLost.Registered.publicKey .linuxRV b.input)) := by
  refine KeyAt.loss (old := old) b.input ?_ ?_ idx mode ?_
  · refine ctx.storage.trans ?_
    unfold lossBuffers lossLayout
    rw [(bound_calls e d).dest,(bound_calls e d).ret]
  · change Progress _ _ _ _ _ (RefLost.Registered.stateBytes (mappedBytesView b.physical b.initial) (RefLost.RISCV64.buffers b))
    rw [ctx.storage,ctx.initial,ctx.physical];exact prev
  · change RefLost.Registered.request (mappedBytesView b.physical b.initial) (RefLost.RISCV64.buffers b) = _
    rw [ctx.storage,ctx.initial,ctx.physical];exact h.requestLoss e idx

theorem handlerSafe (e : Loaded l a) :
    ∀ ev ∈ handlerTrace a, allowed .linuxRV (buffers a) ev := by
  refine joined (testTraceSafe e) (joined (chooseTraceSafe e) ?_)
  split
  · exact singleCall e .ack
  · exact joined (lossTraceSafe e) (singleCall e .loss)

theorem handlerShort (a : Invocation) : (handlerTrace a).length ≤ 24 := by
  unfold handlerTrace
  dsimp only
  split <;> simp [testTrace,chooseTrace,lossTrace]

def budget (p : Buffers) := 2240 + 2448 * p.extent


end Quic.RecordGone.RISCV64