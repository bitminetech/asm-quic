import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CCMemory
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

structure PCFrame (a : Invocation os) (s : State) (off : Nat) : Prop extends Control a s where
  pc : AtSite a s off
  reduced : Reduced a.input (arena a s)
  connPtr : reg s 19 = (connection a)
  span : getLocal (buffers a) s.mem 48 = (spanWord a.input.x)

theorem CCStart.resume (h : CCStart a s) (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (nz : lastLoss a.input.x ≠ 0) (z : CCEnv a d) :
    ∃ es t, CCRun (d.load .congestion) s es t ∧ es.length ≤ 16 ∧ PCFrame a t 564 := by
  let p := buffers a
  obtain ⟨es,t,run,ret,mem,bound⟩ := h.execute e z
  obtain ⟨w,view⟩ := h.memory (t := t) e valid mem
  obtain ⟨_,sp,running,_,regs,env⟩ := ret
  have fixed : Fixed a t := by
    refine ⟨(congrArg State.vregs env).trans h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    refine Eq.trans (regs j ?_ ?_ ?_)
      (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
    all_goals intro bad;subst j;contradiction
  have pc := run.raw.2
  rw [continuation_eq (bound_calls e d)] at pc
  have saved (j : Nat) (fit : j + 8 ≤ 176) :
      t.mem.read64 (slot p j) = s.mem.read64 (slot p j) := by
    apply w.read64
    have inStack := e.geometry.stack_read (frameScope e.geometry j 8 fit (by decide))
    exact fun _ hi hit => e.geometry.stateApart _ hit (offset_in e.geometry.stackValid inStack hi)
  exact ⟨es,t,run,bound,⟨running,sp.trans h.sp,fixed,h.saved.stateWrite e.geometry w,
    h.writes.trans (w.weaken fun _ => Or.inl)⟩,pc,⟨_,h.progress,cc_effect (a := a.input) nz view⟩,
    (regs 19 (by decide) (by decide) (by decide)).trans h.connPtr,(saved 160 (by decide)).trans h.span⟩

end Quic.DetectLoss.Machine.ARM64
