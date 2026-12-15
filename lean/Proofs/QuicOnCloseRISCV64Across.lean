import Proofs.QuicOnCloseRISCV64Reach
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

theorem target (s : RAMMachine) : (transition c s).base = c.g.d.close.base := by
  change c.g.d.close.timer - 224 = c.g.d.close.base
  unfold ConnClose.Linked.Load.timer ConnClose.Linked.Load.base
  rw [c.g.d.installation,c.g.d.closeSlide,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  decide +kernel

theorem resumeAlign : Sail.BitVec.access c.g.d.close.returnPC 0 = 0#1 := by
  rw [(closeDestination c).2,← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,
    c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  decide +kernel

theorem sourceAcross (g : Installation c) (f : Kept c s) :
    ConnClose.Linked.LoadedCall c.g.d.close (fun a => mappedBytes (mapping c.g s) a 1) := by
  intro i hi
  refine Eq.trans ?_ (g.source i hi)
  apply viewEq
  intro j hj
  have z : j = 0 := by omega
  rw [z]
  simp [atByte]
  have hit := c.grants.code c.g.d.code (by simp [Data.texts]) _ (callSite c.grants.loans i hi)
  exact congrArg (fun x => Option.getD x 0) (f.footprint _ hit).symm

end Quic.OnClose.RVBody
