import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCMemory
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

theorem PCStart.resume (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (nz : Quic.DetectLoss.Registered.span a.input.x ≠ 0)
    (ack : a.input.x.largestAcked ≠ none) (z : PCEnv a d) :
    ∃ es t, PCRun a (d.load .persistent) s es t ∧ es.length ≤ 25 ∧
      Control a t ∧ AtSite a t 685 ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  let p := buffers a
  obtain ⟨es,t,run,bound,ret,mem⟩ := h.execute e valid ne z
  obtain ⟨w,view⟩ := h.memory (t := t) e mem
  obtain ⟨_,running,regs,env⟩ := ret
  have fixed : Fixed a t := by
    refine Eq.trans ?_ h.fixed
    simp only [Prod.mk.injEq] at env
    obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
    simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]
  have sp : t.regs.rsp = frame p := by
    rw [regs]
    change s.regs.rsp + 8 = frame p
    rw [h.sp,BitVec.sub_add_cancel]
  have pc := run.raw.2
  rw [continuation_eq (bound_calls e d)] at pc
  exact ⟨es,t,run,bound,⟨running,sp,fixed,h.saved.stateWrite e.geometry w,
    h.writes.trans (w.weaken fun _ => Or.inl)⟩,pc,h.reduced.finish valid ack (pc_effect (a := a.input) nz view)⟩

end Quic.DetectLoss.Machine.X86_64
