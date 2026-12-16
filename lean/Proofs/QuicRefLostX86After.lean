import Proofs.QuicRefLostX86Guard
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


theorem StreamStart.after (h : StreamStart a s) (e : Loaded l a)
    (c : StreamLoss.X86_64.Call (lossOS os)) (start : c.s = s)
    (buf : c.d.b = streamBuffers z (buffers a) (answer a))
    (abi : StreamLoss.X86_64.ABI c t) (frameOK : StreamLoss.X86_64.Frame c t)
    (f : Handoff z a.input (packet a) (bytes s.mem) (answer a) w) :
    Control a t ∧ AtSite a t (resumeOffset .stream) := by
  let b := streamBuffers z (buffers a) (answer a)
  have bound := bound_calls e d
  have ret : b.ret = linkPC (buffers a) .stream := continuation_eq bound _
  unfold StreamLoss.X86_64.ABI at abi
  unfold StreamLoss.X86_64.Frame at frameOK
  rw [start,buf] at abi
  rw [start,buf] at frameOK
  have cover {v : Address} (m : b.ram.Contains v ∨ (StreamLoss.X86_64.frame b).Contains v) :
      lossWrites os.profile (buffers a) v := by
    apply f.lift
    rcases m with m|m
    · exact .inl m
    right
    have eq : StreamLoss.X86_64.stack b = b.stack os.profile := by cases os <;> rfl
    change (b.stack os.profile).Contains v
    rw [← eq]
    exact ⟨m.1,Nat.lt_of_lt_of_le m.2 (Nat.add_le_add_left (by decide : 128 ≤ 136) _)⟩
  have changeMem : MemoryFrame (lossWrites os.profile (buffers a)) s.mem t.mem := by
    intro v away
    exact frameOK v (fun hit => away (cover (.inl hit))) (fun hit => away (cover (.inr hit)))
  have saved := h.saved.childWrite e.geometry changeMem
  have wr := h.writes.trans (changeMem.weaken fun _ hit => loss_mutable hit)
  obtain ⟨run,pc,sp,env,regs⟩ := abi
  refine ⟨⟨run,?_,⟨env.trans h.fixed.1,?_,?_⟩,saved,wr⟩,pc.trans ret⟩
  · rw [sp,h.sp,BitVec.sub_add_cancel]
  · exact (regs .r14 (by unfold HeapAlloc.X86_64.preserved;decide)).trans h.fixed.2.1
  · exact (regs .r15 (by unfold HeapAlloc.X86_64.preserved;decide)).trans h.fixed.2.2

end Quic.RefLost.X86_64
