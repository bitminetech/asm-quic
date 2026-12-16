import Proofs.QuicRefLostARM64Guard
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


theorem StreamStart.after (h : StreamStart a s) (e : Loaded l a)
    (c : StreamLoss.ARM64.Call (lossOS os)) (start : c.s = s)
    (buf : c.d.b = streamBuffers z (buffers a) (answer a))
    (abi : StreamLoss.ARM64.ABI c t) (frameOK : StreamLoss.ARM64.Frame c t)
    (f : Handoff z a.input (packet a) (bytes s.mem) (answer a) w) :
    Control a t ∧ AtSite a t (resumeOffset .stream) := by
  let b := streamBuffers z (buffers a) (answer a)
  have bound := bound_calls e d
  have ret : b.ret = linkPC (buffers a) .stream := continuation_eq bound _
  unfold StreamLoss.ARM64.ABI at abi
  unfold StreamLoss.ARM64.Frame at frameOK
  rw [start,buf] at abi
  rw [start,buf] at frameOK
  have cover {v : Address} (m : b.ram.Contains v ∨ (StreamLoss.ARM64.frame b).Contains v) :
      lossWrites os.profile (buffers a) v := by
    apply f.lift
    rcases m with m|m
    · exact .inl m
    right
    have eq : StreamLoss.ARM64.frame b = b.stack os.profile := by cases os <;> rfl
    exact eq ▸ m
  have changeMem : MemoryFrame (lossWrites os.profile (buffers a)) s.mem t.mem := by
    refine ⟨?_,frameOK.2.1,frameOK.2.2⟩
    intro v away
    exact frameOK.1 v (fun hit => away (cover (.inl hit))) (fun hit => away (cover (.inr hit)))
  have saved := h.saved.childWrite e.geometry changeMem
  have wr := h.writes.trans (changeMem.weaken fun _ hit => loss_mutable hit)
  obtain ⟨run,pc,sp,vec,regs⟩ := abi
  refine ⟨⟨run,sp.trans h.sp,⟨vec.trans h.fixed.1,?_⟩,saved,wr⟩,pc.trans ret⟩
  intro i hi a1 a2 a3 a4 a5 a6 a7 a8
  exact (regs i hi).trans (h.fixed.2 _ hi a1 a2 a3 a4 a5 a6 a7 a8)

end Quic.RefLost.ARM64
