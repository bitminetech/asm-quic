import Proofs.QuicRefLostX86SpaceEvidence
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

theorem SpaceEvidence.localWrite (ev : SpaceEvidence a s t) :
    t.mem = putLocal (buffers a) s.mem 0 (spaceWord a) := by
  have mem := ev.mem
  rw [local_arg] at mem
  exact mem

structure SpaceFound (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset .space)
  connPtr : s.regs.r12 = connection a
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  result : getLocal (buffers a) s.mem 0 = spaceWord a


theorem SpaceEvidence.fixed (ev : SpaceEvidence a s t) (h : SpaceStart a s) :
    Fixed a t ∧ t.regs.r12 = connection a ∧ t.regs.rbp = frameRef a := by
  have saved := ev.keeps
  have env := ev.ambient
  simp only [Space.X86_64.nonvolatile,Space.X86_64.ambient,Prod.mk.injEq] at saved env
  obtain ⟨rbx,rbp,r12,r13,r14,r15⟩ := saved
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
  refine ⟨⟨Eq.trans ?_ h.fixed.1,r14.trans h.fixed.2.1,r15.trans h.fixed.2.2⟩,r12.trans h.connPtr,rbp.trans h.refPtr⟩
  simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]

theorem SpaceEvidence.found (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    SpaceFound a t := by
  have g := e.geometry
  have mem := ev.localWrite
  have spills := h.saved.put g 0 (by decide) (spaceWord a)
  have stack := h.stack.trans (local_frame g s.mem 0 (by decide) (spaceWord a))
  have read := local_written g s.mem 0 (by decide) (spaceWord a)
  rw [← mem] at spills stack read
  have wr := stack.weaken (more := mutable os.profile (buffers a)) fun _ => Or.inr
  obtain ⟨fixed,base,refPtr⟩ := ev.fixed h
  refine ⟨⟨ev.live,?_,fixed,spills,wr⟩,ev.pc,base,refPtr,stack,read⟩
  rw [ev.sp,h.sp,BitVec.sub_add_cancel]

end Quic.RefLost.X86_64
