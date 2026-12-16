import Proofs.QuicRefLostX86Locals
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


structure Found (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset .find)
  base : s.regs.rbx = (buffers a).state
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  result : getLocal (buffers a) s.mem 0 = answer a


theorem FindEvidence.fixed (ev : FindEvidence a s t) (h : FindStart a s) :
    Fixed a t ∧ t.regs.rbx = (buffers a).state ∧ t.regs.rbp = frameRef a := by
  have saved := ev.keeps
  have env := ev.ambient
  simp only [RefStream.X86_64.nonvolatile,RefStream.X86_64.ambient,Prod.mk.injEq] at saved env
  obtain ⟨rbx,rbp,r12,r13,r14,r15⟩ := saved
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
  refine ⟨⟨Eq.trans ?_ h.fixed.1,r14.trans h.fixed.2.1,r15.trans h.fixed.2.2⟩,rbx.trans h.base,rbp.trans h.refPtr⟩
  simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]

theorem FindEvidence.mask (ev : FindEvidence a s t) {mask : Address} (held : s.regs.r13 = mask) :
    t.regs.r13 = mask := by
  have saved := ev.keeps
  simp only [RefStream.X86_64.nonvolatile,Prod.mk.injEq] at saved
  exact saved.2.2.2.1.trans held

theorem FindEvidence.found (ev : FindEvidence a s t) (e : Loaded l a) (h : FindStart a s) :
    Found a t := by
  have g := e.geometry
  have mem := ev.localWrite
  have spills := h.saved.put g 0 (by decide) (answer a)
  have stack := h.stack.trans (local_frame g s.mem 0 (by decide) (answer a))
  have read := local_written g s.mem 0 (by decide) (answer a)
  rw [← mem] at spills stack read
  have wr := stack.weaken (more := mutable os.profile (buffers a)) fun _ => Or.inr
  obtain ⟨fixed,base,refPtr⟩ := ev.fixed h
  refine ⟨⟨ev.live,?_,fixed,spills,wr⟩,ev.pc,base,refPtr,stack,read⟩
  rw [ev.sp,h.sp,BitVec.sub_add_cancel]

end Quic.RefLost.X86_64
