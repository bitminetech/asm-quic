import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PCMemory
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

theorem PCStart.resume (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (nz : Quic.DetectLoss.Registered.span a.input.x ≠ 0)
    (ack : a.input.x.largestAcked ≠ none) (z : PCEnv a d) :
    ∃ es t, PCRun a (d.load .persistent) s es t ∧ es.length ≤ 27 ∧
      Control a t ∧ AtSite a t 584 ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  let p := buffers a
  obtain ⟨es,t,run,bound,ret,mem⟩ := h.execute e valid ne z
  obtain ⟨w,view⟩ := h.memory (t := t) e mem
  obtain ⟨_,running,_,regs,env⟩ := ret
  have sp := congrArg State.sp env
  change t.sp = s.sp at sp
  have fixed : Fixed a t := by
    refine ⟨(congrArg State.vregs env).trans h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    refine Eq.trans (regs j ?_ ?_ ?_)
      (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
    all_goals intro bad;subst j;contradiction
  have pc := run.raw.2
  rw [continuation_eq (bound_calls e d)] at pc
  exact ⟨es,t,run,bound,⟨running,sp.trans h.sp,fixed,h.saved.stateWrite e.geometry w,
    h.writes.trans (w.weaken fun _ => Or.inl)⟩,pc,h.reduced.finish valid ack (pc_effect (a := a.input) nz view)⟩

end Quic.DetectLoss.Machine.ARM64
