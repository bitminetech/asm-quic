import Proofs.QuicRefLostARM64After
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {z : LossLink d}


def ChildTrace (os : OS) (k : StreamLoss.Registered.Public) (es : List StreamLoss.ARM64.Event) :=
  ∃ nested, StreamLoss.Registered.Nested (StreamLoss.ARM64.model (lossOS os)).child k nested ∧
    es = (StreamLoss.ARM64.model (lossOS os)).trace k nested

theorem StreamStart.resume (h : StreamStart a s) (e : Loaded l a)
    (env : FindEnv a d) (y : StreamEnv a z)
    (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    ∃ es u t, StreamRun a z (answer a) s es u ∧ es.length ≤ 312 ∧
      ChildTrace os (h.handoff e env y kind live).data.key es ∧
      Steps (buffers a).entry (streamExit (buffers a)) u t ∧
      Returned a t ∧ View (buffers a) (arena a t) (update (arena a a.initial) (req a)) := by
  have f := h.handoff e env y kind live
  obtain ⟨c,u,es,start,buf,out,key,w⟩ := h.invoke e env y kind live
  obtain ⟨ctrl,pc⟩ := h.after e c start buf w.abi w.frame f
  obtain ⟨t,tail,ret,mem⟩ := exit_stream e ctrl pc
  refine ⟨es,u,t,⟨c,start,buf,w⟩,w.bound,?_,tail,ret,?_⟩
  · rw [← key];exact w.trace
  have eff : View (buffers a) (arena a u) (update (arena a a.initial) (req a)) := by
    apply f.outputView (result := bytes u.mem) (by cases os <;> rfl) buf out
    exact w.result.bytes
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.ARM64
