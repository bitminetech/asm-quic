import Proofs.QuicOnCloseX86_64Saved
import Expected.QuicOnCloseX86_64World

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)

open Quic.PTOPeriodUncapped.X86_64 (nonvolatile ambient)

theorem preservedAtCall (h : Back c t es) (yes : c.d.active) :
    HeapFree.X86_64.ambient (launchClose c t) = HeapFree.X86_64.ambient c.s := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have same := (writeRun c h yes.1 yes.2).2.2.2.2.2
  exact same.trans (abi.2.2.2.1.trans (launchAmbient c))

theorem transfer (s u : Cpu) (same : ambient u = ambient s) :
    HeapFree.X86_64.ambient u = HeapFree.X86_64.ambient s := by
  simp only [ambient,HeapFree.X86_64.ambient,Prod.mk.injEq] at same ⊢
  exact ⟨same.2.2.2.2.2,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1⟩

theorem resumed (h : Back c t es) (yes : c.d.active) (g : Installation c)
    (f : Closed c (launchClose c t) u) (saved : ConnClose.X86_64.Saved (launchClose c t) u)
    (pc : u.rip = (launchClose c t).mem.readSize .q (launchClose c t).regs.rsp)
    (zero : u.regs.rax = 0) (sp : u.regs.rsp = (launchClose c t).regs.rsp + 8) : Returning c u := by
  have r := passed c h yes g
  obtain ⟨live,regs,env⟩ := saved
  refine ⟨stillLoaded c yes r f,live,pc.trans (r.link.trans (closeResume c)),?_,
    (savedAfter c h yes f (i := 16) (.inl rfl)).trans (reloaded c h).1,
    (savedAfter c h yes f (i := 24) (.inr rfl)).trans (reloaded c h).2.1,
    (transfer _ _ env).trans (preservedAtCall c h yes),?_,zero⟩
  · rw [sp,r.sp,spEq,baseEq,BitVec.add_assoc];rfl
  · intro x ok ne
    refine Eq.trans ?_ (registerAtCall c h yes x ok ne)
    simp only [nonvolatile,Prod.mk.injEq] at regs
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact regs.2.1
    · exact regs.2.2.1
    · exact regs.2.2.2.1
    · exact regs.2.2.2.2.1
    · exact regs.2.2.2.2.2

end Quic.OnClose.X86_64
