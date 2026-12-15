import Proofs.QuicOnCloseRISCV64Timer
import Expected.QuicOnCloseRISCV64World
import Proofs.QuicOnCloseSites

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

theorem transitionEntry (a : Node c.g.d) (g : Installation c) (yes : c.g.d.active) (r : Passed c s) :
    Quic.ConnClose.RISCV64.Entry (placement c) (transition c s) := by
  constructor
  · rw [target];exact r.pc
  · exact r.slot
  · exact r.clock
  · exact r.error
  · exact r.reason
  · exact r.sp
  · exact r.link
  · exact resumeAlign c
  · exact g.close_codeAlign
  · rw [target];exact g.closeText.valid
  · exact (connExtent yes).1
  · exact a.clockAligned
  · exact c.grants.loans.errorSize.1
  · change c.g.d.base.toNat % 8 = 0
    rw [← outputEq c];exact c.grants.loans.reasonSize.1
  · change PTOPeriodUncapped.extent c.g.d.base 8
    rw [← outputEq c];exact c.grants.loans.reasonSize
  · exact g.close_reasonError
  · exact c.grants.loans.errorSize
  · exact connExtent yes
  · exact a.clockSize
  · exact g.close_contiguous
  · exact g.close_readSeparate
  · exact g.close_timerSeparate
  · exact g.front s r.kept.st

theorem closeEntry (a : Node c.g.d) (g : Installation c) (yes : c.g.d.active) (r : Passed c s) :
    Quic.ConnClose.RISCV64.EntryAt c.g.d.close (enter c s) :=
  ⟨rfl,transitionEntry c a g yes r,
    ⟨timerEntry c a g yes r,g.boundary s r.kept.st,g.leaf s r.kept.st⟩,
    target c s,rfl,sourceAcross c g r.kept⟩

end Quic.OnClose.RVBody
