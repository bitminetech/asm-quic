import Expected.QuicRecordGonePublic
import Proofs.QuicRecordGoneX86Prelude
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {z : Deployment l a} {i : Nat} {f : FrameCall} {old : List Nat}

def project (a : Invocation os) := header (bytes a.initial.mem) (buffers a)
def projected (a : Invocation os) := KeyAt os.profile (bytes a.initial.mem) (buffers a)

inductive Appearance (os : OS) (p : Buffers) (lead : List Event) : FrameKey → FrameLog → Prop where
  | ack {key log} (visible : RefAcked.X86_64.TraceEvidence os key log) :
      Appearance os p lead (.ack key) (.ack lead log (resumeTrace p ++ advanceTrace p))
  | loss {key log} (visible : RefLost.X86_64.TraceEvidence os key log) :
      Appearance os p lead (.loss key) (.loss lead log (advanceTrace p))

def Shown (a : Invocation os) (i : Nat) (log : FrameLog) :=
  ∃ k, projected a i k ∧ Appearance os (buffers a) (handlerTrace a) k log

theorem FrameStart.keyAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (idx : (frames a)[i]? = some f) (mode : f.acknowledged = true)
    {b : RefAcked.X86_64.Invocation os} (ctx : AckContext a d s b) :
    projected a i (.ack (RefAcked.Registered.publicKey os.profile b.input)) := by
  refine KeyAt.ack (old := old) b.input ?_ ?_ idx mode ?_
  · refine ctx.storage.trans ?_
    unfold ackBuffers ackLayout
    rw [(bound_calls e d).dest,(bound_calls e d).ret]
  · change Progress _ _ _ _ _ (RefAcked.Registered.stateBytes (bytes b.initial.mem) (RefAcked.X86_64.buffers b))
    rw [ctx.storage,ctx.initial];exact prev
  · change RefAcked.Registered.refOffset (bytes b.initial.mem) (RefAcked.X86_64.buffers b) = _
    rw [ctx.storage,ctx.initial];exact h.reference e idx

theorem FrameStart.keyLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (idx : (frames a)[i]? = some f) (mode : f.acknowledged = false)
    {b : RefLost.X86_64.Invocation os} (ctx : LossContext a d s b) :
    projected a i (.loss (RefLost.Registered.publicKey os.profile b.input)) := by
  refine KeyAt.loss (old := old) b.input ?_ ?_ idx mode ?_
  · refine ctx.storage.trans ?_
    unfold lossBuffers lossLayout
    rw [(bound_calls e d).dest,(bound_calls e d).ret]
  · change Progress _ _ _ _ _ (RefLost.Registered.stateBytes (bytes b.initial.mem) (RefLost.X86_64.buffers b))
    rw [ctx.storage,ctx.initial];exact prev
  · change RefLost.Registered.request (bytes b.initial.mem) (RefLost.X86_64.buffers b) = _
    rw [ctx.storage,ctx.initial];exact h.requestLoss e idx

theorem handlerSafe (e : Loaded l a) :
    ∀ ev ∈ handlerTrace a, allowed os.profile (buffers a) ev := by
  refine joined (testTraceSafe e) (joined (chooseTraceSafe e) ?_)
  split
  · exact singleCall e .ack
  · exact joined (lossTraceSafe e) (singleCall e .loss)

theorem handlerShort (a : Invocation os) : (handlerTrace a).length ≤ 24 := by
  unfold handlerTrace
  dsimp only
  split <;> simp [testTrace,chooseTrace,lossTrace]

def budget (p : Buffers) := 2240 + 2448 * p.extent


end Quic.RecordGone.X86_64