import Proofs.QuicOnLossTimerX86SpaceSaved
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

structure Anchored (a : Invocation os) (s : Cpu) : Prop where
  bank : Saved a (bytes s.mem)
  view : View a.b (bytes s.mem) (original a)
  state : s.regs.r15 = a.b.state
  conn : s.regs.rbx = a.b.connection
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial


def Across (s t : Cpu) :=
  t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14

def afterLookup (os : OS) (k : Lookup) := callOffset os.profile k.index + os.profile.callLength

structure SpaceBack (a : Invocation os) (k : Lookup) (x : Address) (s t : Cpu) : Prop where
  ready : Ready a t (afterLookup os k)
  keeps : Across s t
  result : wordAt (bytes t.mem) (a.b.pnOutput os.profile) = Space.Registered.result x

theorem SpaceEvidence.back (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) (c : Anchored a s) : SpaceBack a k x s t := by
  obtain ⟨f,bank,view,result⟩ := ev.restore e h c.bank c.view
  have savedRegs := ev.keeps
  have env := ev.ambient
  simp only [Space.X86_64.nonvolatile,Space.X86_64.ambient,Prod.mk.injEq] at savedRegs env
  obtain ⟨rbx,rbp,r12,r13,r14,r15⟩ := savedRegs
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
  refine ⟨⟨⟨⟨ev.pc,ev.live,f⟩,?_,bank,?_⟩,view,r15.trans c.state,rbx.trans c.conn⟩,
    ⟨rbp,r12,r13,r14⟩,result⟩
  · rw [ev.sp,h.sp,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl]
    exact BitVec.sub_add_cancel _ _
  · refine Eq.trans ?_ c.ambient
    simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]

theorem SpaceStart.invoke (h : SpaceStart a k x s) (e : Loaded load a)
    (z : SpaceEnv a) (c : Anchored a s) :
    ∃ t, SpaceRun (a.calls k.index) s (pnTrace a k) t ∧
      SpaceBack a k x s t ∧ (pnTrace a k).length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a.b k os.profile) := by
  obtain ⟨es,t,run,ev,rflTrace,len,foot⟩ := h.evidence e z
  subst es
  exact ⟨t,run,ev.back e h c,len,foot⟩

end Quic.OnLossTimer.X86_64
