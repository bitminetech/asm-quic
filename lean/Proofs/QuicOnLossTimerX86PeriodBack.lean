import Proofs.QuicOnLossTimerX86PeriodEvidence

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

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)
theorem localWork (e : Loaded load a) : Local a (a.b.work os.profile) := by
  unfold Local
  rw [frame_eq _ os,e.geometry.work_nat,show workOffset os.profile = 32 by cases os <;> rfl]
  omega

theorem localNext (e : Loaded load a) : Local a (a.b.work os.profile + 8) := by
  unfold Local
  rw [frame_eq _ os,e.geometry.next_nat,show workOffset os.profile = 32 by cases os <;> rfl]
  omega

theorem PeriodEvidence.restore (ev : PeriodEvidence a x s t) (e : Loaded load a)
    (h : PeriodStart a x s) (c : Anchored a s) :
    Framed a t ∧ Saved a (bytes t.mem) ∧ View a.b (bytes t.mem) (original a) ∧
      (∀ w, (periodResult a x).2 = some w → wordAt (bytes t.mem) (a.b.work os.profile + 8) = w) ∧
      wordAt (bytes t.mem) (frameBase a.b) = wordAt (bytes s.mem) (frameBase a.b)
    := by
  have mem := ev.mem
  cases res : (periodResult a x).2 with
  | none =>
    rw [res] at mem
    change t.mem = s.mem at mem

    have f : Framed a t := by unfold Framed;rw [mem];exact h.framed
    rw [mem]
    exact ⟨f,c.bank,c.view,by simp,rfl⟩

  | some w =>
    rw [res] at mem

    have stored : t.mem = s.mem.writeSize .q (a.b.work os.profile + 8) w := mem
    obtain ⟨f,eq⟩ := store_at e h.framed (.inr e.geometry.workNext.write) stored

    rw [eq]
    refine ⟨f,c.bank.store e (localNext e) _,c.view.stack e.geometry e.geometry.workNext.read _,?_,?_⟩
    · intro v same
      cases Option.some.inj same
      exact wordWritten _ _ _

    · apply wordPreserved
      rw [frame_eq _ os,e.geometry.next_nat]
      omega

structure PeriodBack (a : Invocation os) (x : Address) (s t : Cpu) : Prop where
  ready : Ready a t 256
  keeps : Across s t
  status : t.regs.rax = (periodResult a x).1
  result : ∀ w, (periodResult a x).2 = some w → wordAt (bytes t.mem) (a.b.work os.profile + 8) = w
  slot : wordAt (bytes t.mem) (frameBase a.b) = wordAt (bytes s.mem) (frameBase a.b)

theorem PeriodEvidence.back (ev : PeriodEvidence a x s t) (e : Loaded load a)
    (h : PeriodStart a x s) (c : Anchored a s) : PeriodBack a x s t := by
  obtain ⟨f,bank,view,result,slot⟩ := ev.restore e h c
  have savedRegs := ev.keeps
  have env := ev.ambient
  simp only [PTOPeriodUncapped.X86_64.nonvolatile,PTOPeriodUncapped.X86_64.ambient,Prod.mk.injEq] at savedRegs env
  obtain ⟨rbx,rbp,r12,r13,r14,r15⟩ := savedRegs
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
  refine ⟨⟨⟨⟨ev.pc.trans (by cases os <;> rfl),ev.live,f⟩,?_,bank,?_⟩,view,r15.trans c.state,rbx.trans c.conn⟩,
    ⟨rbp,r12,r13,r14⟩,ev.status,result,slot⟩
  · rw [ev.sp,h.sp,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl]
    exact BitVec.sub_add_cancel _ _
  · refine Eq.trans ?_ c.ambient
    simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]


end Quic.OnLossTimer.X86_64
