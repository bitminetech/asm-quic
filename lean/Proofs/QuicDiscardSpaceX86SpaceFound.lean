import Proofs.QuicDiscardSpaceX86Locals
import Proofs.QuicDiscardSpaceX86SpaceEvidence
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

theorem SpaceEvidence.localWrite (ev : SpaceEvidence a s t) :
    t.mem = putLocal (buffers a) s.mem 0 (spaceResult a) := by
  have mem := ev.mem
  rw [local_arg] at mem
  exact mem

structure AfterSpace (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry 40
  base : s.regs.r15 = (buffers a).state
  request : s.regs.rbp = ((buffers a).request)
  connPtr : s.regs.rbx = (connection a)
  view : View (buffers a) (arena a s) (arena a a.initial)

structure SpaceFound (a : Invocation os) (s : Cpu) : Prop
    extends AfterSpace a s where
  success : s.regs.rax = 0
  result : getLocal (buffers a) s.mem 0 = spaceResult a

theorem SpaceEvidence.found (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    SpaceFound a t := by
  have g := e.geometry
  have mem := ev.localWrite
  have spills := h.saved.put g 0 (by decide) (spaceResult a)
  have stack := local_frame g s.mem 0 (by decide) (spaceResult a)
  have read := local_written g s.mem 0 (by decide) (spaceResult a)
  rw [← mem] at spills stack read
  have wr := h.writes.trans (stack.weaken fun _ => Or.inr)
  have view : View (buffers a) (arena a t) (arena a s) :=
    keep_state stack g.stateValid fun _ st hit => g.stateApart _ st (stack_in hit)
  have saved := ev.keeps
  have env := ev.ambient
  simp only [Space.X86_64.nonvolatile,Space.X86_64.ambient,Prod.mk.injEq] at saved env
  obtain ⟨rbx,rbp,r12,r13,r14,r15⟩ := saved
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
  refine ⟨⟨⟨ev.live,?_,?_,spills,wr⟩,ev.pc,r15.trans h.base,rbp.trans h.request,
    rbx.trans h.connPtr,view.trans h.view⟩,ev.success,read⟩
  · rw [ev.sp,h.sp,BitVec.sub_add_cancel]
  · refine Eq.trans ?_ h.fixed
    simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]

end Quic.DiscardSpace.Machine.X86_64
