import Expected.QuicRefLostX86StreamRun
import Proofs.QuicStreamLostX86_64Equal
import Proofs.QuicRefLostX86Attach
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {z : LossLink d}


variable {es : List StreamLoss.X86_64.Event} {v : Address}

theorem StreamRun.raw (h : StreamRun a z v s es t) : streamRaw z (buffers a) v s t := by
  obtain ⟨c,initial,layout,w⟩ := h
  unfold streamRaw
  rw [← initial,← layout]
  exact w.first

theorem stream_unique {u : Cpu} (left : streamRaw z p v s t) (right : streamRaw z p v s u) : t = u :=
  Quic.SetLossTimer.RFC9002.First.unique left right

theorem loss_equal (os : OS) : Equal (StreamLoss.Registered.requirements (StreamLoss.X86_64.model (lossOS os))) := by
  cases os with
  | linux => exact StreamLoss.X86_64.linux_equal
  | windows => exact StreamLoss.X86_64.windows_equal
  | macos => exact StreamLoss.X86_64.macos_equal

theorem StreamStart.invoke (h : StreamStart a s) (e : Loaded l a)
    (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    let f := h.handoff e y kind live
    ∃ c : StreamLoss.X86_64.Call (lossOS os), ∃ (t : Cpu) (es : List StreamLoss.X86_64.Event),
      c.s = s ∧ c.d.b = streamBuffers z (buffers a) (answer a) ∧
      c.d.output = f.data.output ∧ c.d.key = f.data.key ∧ StreamLoss.Registered.Witness (StreamLoss.X86_64.model (lossOS os)) c t es := by
  intro f
  obtain ⟨c,start,buf,out,key⟩ := h.attach e y kind live
  obtain ⟨t,es,w⟩ := (loss_equal os).terminationAndBounds.1 c
  exact ⟨c,t,es,start,buf,out,key,w⟩

end Quic.RefLost.X86_64
