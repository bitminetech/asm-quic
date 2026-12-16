import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCMemory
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

structure PCFrame (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends Control a s where
  pc : AtSite a s off
  reduced : Reduced a.input (arena a s)
  connPtr : s.regs.rbx = (connection a)
  span : s.mem.readSize .q (slot (buffers a) 96) = (spanWord a.input.x)

theorem CCStart.resume (h : CCStart a s) (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (nz : lastLoss a.input.x ≠ 0) (z : CCEnv a d) :
    ∃ es t, CCRun (d.load .congestion) s es t ∧ es.length ≤ 16 ∧ PCFrame a t 664 := by
  let p := buffers a
  obtain ⟨es,t,run,ret,mem,bound⟩ := h.execute e z
  obtain ⟨w,view⟩ := h.memory (t := t) e valid mem
  obtain ⟨_,regs,running,env⟩ := ret
  have fixed : Fixed a t := by
    refine Eq.trans ?_ h.fixed
    simp only [CCLost.X86_64.ambient,Prod.mk.injEq] at env
    obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
    simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]
  have sp : t.regs.rsp = frame p := by
    rw [regs]
    change s.regs.rsp + 8 = frame p
    rw [h.sp,BitVec.sub_add_cancel]
  have pc := run.raw.2
  rw [continuation_eq (bound_calls e d)] at pc
  have saved (j : Nat) (fit : j + 8 ≤ 168) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    apply w.read64
    have inStack := e.geometry.stack_read (frameScope e.geometry j 8 fit (by decide))
    exact fun _ hi hit => e.geometry.stateApart _ hit (offset_in e.geometry.stackValid inStack hi)
  exact ⟨es,t,run,bound,⟨running,sp,fixed,h.saved.stateWrite e.geometry w,
    h.writes.trans (w.weaken fun _ => Or.inl)⟩,pc,⟨_,h.progress,cc_effect (a := a.input) nz view⟩,
    by rw [regs];exact h.connPtr,(saved 96 (by decide)).trans h.span⟩

end Quic.DetectLoss.Machine.X86_64
