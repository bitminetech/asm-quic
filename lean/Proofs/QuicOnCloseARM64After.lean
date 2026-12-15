import Proofs.QuicOnCloseARM64Saved
import Expected.QuicOnCloseARM64World

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)

open Quic.PTOPeriodUncapped.ARM64 (ptr ambient)

theorem resumed (h : Back c t es) (yes : c.d.active) (f : Closed c (launchClose c t) u)
    (abi : ConnClose.ARM64.Abi (launchClose c t) u) : Returning c u := by
  have r := passed c h yes
  obtain ⟨⟨sp,live,_,_,regs,env⟩,pc,status⟩ := abi
  have old : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have fp := f.readable _ _ (r.kept.readable _ _ (c.read c.d.stack (by simp) _ _
    (c.loans.localRead (i := 0) (n := 8) (by cases os <;> decide))))
  simp only [atByte,BitVec.add_zero] at fp
  have lr : u.mem.canRead (c.d.base+8) 8 = true := f.readable _ _
    (r.kept.readable _ _ (c.read c.d.stack (by simp) _ _
      (c.loans.localRead (i := 8) (by cases os <;> decide))))
  refine ⟨stillLoaded c yes r f,live,pc.trans (r.link.trans (closeResume c)),
    sp.trans (r.sp.trans (spEq c)),⟨fp,lr⟩,?_,?_,?_,?_,status⟩
  · have eq := savedAfter c yes f (i := 0) (by decide)
    simp only [atByte,BitVec.add_zero] at eq
    exact eq.trans (reloaded c h).1
  · exact (savedAfter c yes f (i := 8) (by decide)).trans (reloaded c h).2.1
  · have same := congrArg State.vregs env
    exact same.trans old.2.2.2.1
  · intro i lo hi
    have eq := regs i lo hi
    have ne : i ≠ 31#5 := by bv_omega
    simp only [ptr,State.readReg64,beq_iff_eq,ne,if_false] at eq
    exact eq.trans (registerAtCall c h i lo hi)

end Quic.OnClose.ARM64
