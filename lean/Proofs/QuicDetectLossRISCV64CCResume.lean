import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCMemory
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

structure PCFrame (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends Control a s where
  pc : AtSite a s off
  reduced : Reduced a.input (arena a s)
  connPtr : HasWord s 9 (connection a)
  span : getLocal (buffers a) (bytes a s) 48 = (spanWord a.input.x)

theorem CCStart.resume (h : CCStart a s) (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (nz : lastLoss a.input.x ≠ 0) (lookup : RecordEnv a d) (z : CCEnv a d) :
    ∃ es t, CCRun a (d.load .congestion) s es t ∧ es.length ≤ 16 ∧ PCFrame a t 466 := by
  let p := buffers a
  obtain ⟨es,t,run,bound,c,call,map,phys,ret,mem⟩ := h.execute e lookup z
  obtain ⟨retains,foot,w,view⟩ := h.memory (t := t) e valid call map phys mem
  obtain ⟨_,_,regs⟩ := ret
  rw [call] at regs
  have fixed : Fixed a t := by
    refine ⟨?_,(fun i hi => (h.fixed.2 _ hi).trans (foot i hi)),h.fixed.retains.trans retains⟩
    intro r outside
    refine (h.fixed.1 r outside).trans (Eq.symm (regs r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
    all_goals intro eq;subst r;apply outside;unfold volatileReg;decide
  have pc := run.raw.2
  rw [continuation_eq (bound_calls e d)] at pc
  exact ⟨es,t,run,bound,⟨(regs .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp,fixed,h.saved.stateWrite e.geometry w,
    h.writes.trans (w.weaken fun _ => Or.inl)⟩,pc,⟨_,h.progress,cc_effect (a := a.input) nz view⟩,
    (regs .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.connPtr,(w.stack e.geometry (d := 176) (by decide)).trans h.span⟩

end Quic.DetectLoss.Machine.RISCV64
