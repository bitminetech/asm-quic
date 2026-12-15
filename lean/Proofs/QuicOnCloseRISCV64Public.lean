import Proofs.QuicOnCloseRISCV64Input
import Expected.QuicOnCloseRISCV64World
import Proofs.QuicOnCloseValues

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

theorem viewPublic (_r : Passed c s)
    (values : Arguments c.g.d (fun a => mappedBytes (mapping c.g s) a 8)) :
    ConnClose.RISCV64.publicView (enter c s) = c.g.d.publicClose := by
  change ConnClose.Registered.Public.mk (transition c s).base
    ⟨c.g.d.close.timer,c.g.d.conn,c.g.d.clock,c.g.d.base,c.g.d.close.returnPC,
      mappedBytes (mapping c.g s) c.g.d.clock 8,⟨2,mappedBytes (mapping c.g s) (c.g.d.conn+0x8e0) 8,mappedBytes (mapping c.g s) (c.g.d.conn+0x8e8) 8,
        mappedBytes (mapping c.g s) (c.g.d.conn+0x830) 8,0⟩⟩ c.g.d.codeWord c.g.d.base (mappedBytes (mapping c.g s) (c.g.d.conn+8) 8)
    (decide (mappedBytes (mapping c.g s) (c.g.d.conn+88) 8 = 0#64)) = _
  have sp : c.g.d.closeSP = c.g.d.base := BitVec.sub_zero _
  have why : c.g.d.reason = c.g.d.base := outputEq c
  rw [target,Data.publicClose,sp,why]
  simp only [values.clock,values.smooth,values.variance,values.delay,values.state,values.prior]
  rfl

end Quic.OnClose.RVBody
