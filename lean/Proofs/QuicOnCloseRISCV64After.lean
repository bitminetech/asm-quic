import Proofs.QuicOnCloseRISCV64Saved
import Expected.QuicOnCloseRISCV64World

noncomputable section
namespace Quic.OnClose.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)

theorem resumed (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active) (g : Installation c)
    (f : Closed c (launchClose c s) u) (frame : Frame c u)
    (abi : ConnClose.RISCV64.Abi (placement c) (transition c (launchClose c s)) u) :
    Returning c u := by
  refine ⟨maintained c g yes (passed c h p yes) f frame abi,?_,abi.2.2.2.1,abi.2.2.2.2,?_⟩
  · exact abi.2.1.trans (congrArg some (closeDestination c).2)
  · exact (linkAfter c g yes f).trans (linkAtCall c h p yes)

theorem inactive (h : Back c t es) (no : ¬ c.g.d.active) (f : u.mem = t.mem) :
    Result c.g.d (bytesAt c c.g.s) (bytesAt c u) := by
  apply untouchedResult no
  intro x hit
  unfold bytesAt
  rw [f]
  exact frozenByte c h x hit

end Quic.OnClose.RVBody
