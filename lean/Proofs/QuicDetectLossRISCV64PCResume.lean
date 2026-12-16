import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCMemory
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

theorem PCStart.resume (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (nz : Quic.DetectLoss.Registered.span a.input.x ≠ 0)
    (ack : a.input.x.largestAcked ≠ none) (lookup : RecordEnv a d) (z : PCEnv a d) :
    ∃ es t, PCRun a (d.load .persistent) s es t ∧ es.length ≤ 39 ∧
      Control a t ∧ AtSite a t 480 ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  let p := buffers a
  obtain ⟨es,t,run,bound,c,b,ret,mem⟩ := h.execute e valid ne lookup z
  obtain ⟨retains,foot,w,view⟩ := h.memory (t := t) e b mem
  obtain ⟨_,_,regs⟩ := ret
  rw [b.initial] at regs
  have fixed : Fixed a t := by
    refine ⟨?_,(fun i hi => (h.fixed.2 _ hi).trans (foot i hi)),h.fixed.retains.trans retains⟩
    intro r outside
    refine (h.fixed.1 r outside).trans (Eq.symm (regs r ⟨?_,?_,?_,?_,?_,?_⟩))
    all_goals intro eq;subst r;apply outside;unfold volatileReg;decide
  have sp : HasWord t 2 (frame p) :=
    (regs .x2 ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩).trans h.sp
  have pc := run.raw.2
  rw [continuation_eq (bound_calls e d)] at pc
  exact ⟨es,t,run,bound,⟨sp,fixed,h.saved.stateWrite e.geometry w,
    h.writes.trans (w.weaken fun _ => Or.inl)⟩,pc,h.reduced.finish valid ack (pc_effect (a := a.input) nz view)⟩

end Quic.DetectLoss.Machine.RISCV64
