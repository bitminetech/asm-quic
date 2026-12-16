import Proofs.QuicRefAckedX86MarkEvidence
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


theorem Spills.stateWrite {m t : Mem} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame p.ram.Contains m t) : Spills p s t := by
  have keep (i : Nat) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.readSize .q (slot p i) = m.readSize .q (slot p i) := by
    apply w.read64
    exact fun _ hi hit => g.stateApart _ hit (offset_in g.stackValid fit hi)
  exact ⟨(keep 48 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbx,
    (keep 40 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbp,
    (keep 56 (returnRoom g)).trans h.link⟩

theorem MarkEvidence.fixed (ev : MarkEvidence a s t) (h : MarkStart a s) : Fixed a t := by
  have env := ev.ambient
  simp only [StreamResetAcked.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
  unfold Fixed
  rw [ev.regs]
  refine ⟨Eq.trans ?_ h.fixed.1,h.fixed.2⟩
  simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]

theorem MarkEvidence.after (ev : MarkEvidence a s t) (e : Loaded l a) (h : MarkStart a s)
    (f : FlagSlot (buffers a) (answer a)) :
    Control a t ∧ AtSite a t (resumeOffset .reset) ∧
    View (buffers a) (arena a t) (resetSlot (arena a a.initial) (answer a).toNat) := by
  have g := e.geometry
  have w : MemoryFrame (buffers a).ram.Contains s.mem t.mem := by
    rw [ev.mem]
    exact MemoryFrame.word _ _ _ fun _ hi => offset_in g.stateValid f.area hi
  have wr := h.writes.trans (w.weaken fun _ => Or.inl)
  refine ⟨⟨ev.live,?_,ev.fixed h,h.saved.stateWrite g w,wr⟩,
    ev.pc,h.effect e f ev.mem⟩
  simp only [ev.regs,h.sp,BitVec.sub_add_cancel]

end Quic.RefAcked.X86_64
