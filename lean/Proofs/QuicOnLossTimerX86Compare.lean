import Proofs.QuicOnLossTimerX86Found
import Proofs.QuicOnLossTimerCursor
import Proofs.QuicStreamDropRxWords
import Proofs.QuicOnLossTimerX86Begin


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

theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

theorem unsignedGE (a b : Address) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

theorem unsignedHi (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have h := different a b f
  have k := unsignedGE a b f
  change (!((Flags.sub .q a b f).zf)) = _ at h
  change (!((Flags.sub .q a b f).cf)) = _ at k
  change ((!((Flags.sub .q a b f).cf)) && (!((Flags.sub .q a b f).zf))) = _
  rw [h,k]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,ne_eq,←BitVec.toNat_inj]
  omega

theorem testZero (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q v u f) = decide (v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]

theorem canonicalSite (e : Loaded load a) (off : Nat) (lt : off < 527) :
    canonical (a.b.entry + BitVec.ofNat 64 off) = true := by
  exact (e.executable _ (e.geometry.site (d := off) (by rw [size];exact lt))).2


theorem unsignedLT (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]


open Quic.SetLossTimer (Space spaceBase unset)

variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def times (a : Invocation os) := lossTime a.b (original a)

structure Leader (a : Invocation os) (s : Cpu) (i : Address) (best : Option Space) : Prop where
  index : s.regs.rbp = i
  minimum : s.regs.r12 = low (times a) best
  chosen : ∀ q : Space, best = some q → s.regs.r13 = q.id

structure Scan (a : Invocation os) (s : Cpu) (pc : Nat) (i : Address) (best : Option Space) : Prop where
  ready : Ready a s pc
  lead : Leader a s i best

theorem Started.scan (h : Started a s) :
    Scan a s 29 0 none :=
  ⟨h.toReady,h.index,h.minimum,by simp⟩

theorem Leader.cross (h : Leader a s i best) (same : Across s t) :
    Leader a t i best := by
  refine ⟨same.1.trans h.index,same.2.1.trans h.minimum,fun q eq => same.2.2.1.trans (h.chosen q eq)⟩

theorem Found.base {u : Cpu} (h : Found a q.id pc u s) :
    s.regs.rax = spaceBase a.b.connection q := by
  have val := h.value
  rw [addressOf,decoder] at val
  exact val

end Quic.OnLossTimer.X86_64
