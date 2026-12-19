import Proofs.QuicOnLossTimerX86PeriodStart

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

theorem PeriodStart.grant (h : PeriodStart a x s) (e : Loaded load a) (z : PeriodEnv a) :
    ∃ q : PTOPeriodUncapped.Registered.Load (periodOS os).profile,
      q.base = a.b.child .period ∧ q.returnPC = a.b.resume os.profile 5 ∧
      (PTOPeriodUncapped.X86_64.model (periodOS os)).entry q s := by
  have g := e.geometry
  have linked := e.bound.period_linked g (h.image e)
  rw [period_profile] at linked
  obtain ⟨q,base,ret,call⟩ := linked
  refine ⟨q,base,ret,?_⟩

  have bytes : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.callArea
  have aligned := g.child_aligned
  have away := g.child_apart
  rw [bytes] at stack aligned away
  have cell := subvalid g.scratch stack
  change (∃ r w x, PTOPeriodUncapped.X86_64.Entry q.base s r w x ∧
    PTOPeriodUncapped.X86_64.PeriodIO s r) ∧ s.mem.readSize .q s.regs.rsp = q.returnPC ∧
    PTOPeriodUncapped.Registered.LoadedCall q (fun a => (s.mem.readSize .b a).truncate 8) s.regs.rdx
  rw [base,ret,h.out]
  refine ⟨⟨a.readable,a.writable,a.executable,?_,?_⟩,h.link,?_⟩
  · constructor
    · exact h.child e z
    · exact h.running
    · exact h.pc
    · exact z.valid
    · exact fun _ hi => (z.executable _ (region_hit z.valid hi)).1
    · exact fun _ hi => (z.executable _ (region_hit z.valid hi)).2
    · rw [h.arg]
      exact (e.readable _ (.inr (.inr (submem g.work.read ⟨Nat.le_refl _,by dsimp;omega⟩)))).2
    · rw [h.link];exact (e.executable _ (g.resumeInside 5)).2
    · rw [h.conn];exact g.connExtent
    · rw [h.arg];exact ⟨g.work.aligned,g.work.fit⟩
    · rw [h.out];exact ⟨g.workNext.aligned,g.workNext.fit⟩
    · rw [h.sp];exact cell
    · rw [h.sp];exact aligned
    · exact h.clear
    · rw [h.arg]
      exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stack g.work.read hi)))).1
    · rw [h.sp]
      exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stack (Geometry.inStack stack) hi)))).1
    · rw [h.out]
      exact fun _ hi => (e.writable _ (.inr (offset_in g.scratch g.workNext.write hi))).1
    · rw [h.conn,h.arg];exact g.connStack g.work
    · rw [h.conn,h.out];exact g.connStack g.workNext
    · rw [h.arg,h.out];exact g.work_apart
    · rw [h.sp,h.out];exact away
    · rw [h.out];exact g.code_apart z.valid z.stack
  · unfold PTOPeriodUncapped.X86_64.PeriodIO
    rw [h.conn,h.out]
    constructor
    · intro o ho
      have fit := g.periodWord ho
      exact ⟨(e.readable _ (.inr (.inl (submem fit ⟨Nat.le_refl _,by dsimp;omega⟩)))).2,
        fun _ hi => (e.readable _ (.inr (.inl (offset_in g.state fit hi)))).1⟩
    · exact (e.writable _ (.inr (submem g.workNext.write ⟨Nat.le_refl _,by dsimp;omega⟩))).2
  · refine ⟨call.1,?_⟩
    intro i hi
    rw [← call.2 i hi]
    simp [Mem.readSize,Mem.readN]

end Quic.OnLossTimer.X86_64
