import Proofs.QuicOnCloseRISCV64Across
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

structure Passed (s : RAMMachine) : Prop where
  kept : Kept c s
  pc : s.regs.get? .PC = some c.g.d.close.base
  sp : s.regs.get? .x2 = some c.g.d.base
  link : s.regs.get? .x1 = some c.g.d.close.returnPC
  slot : s.regs.get? .x10 = some c.g.d.conn
  clock : s.regs.get? .x11 = some c.g.d.clock
  error : s.regs.get? .x12 = some c.g.d.codeWord
  reason : s.regs.get? .x13 = some c.g.d.base

theorem passed (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active) :
    Passed c (launchClose c s) := by
  refine ⟨(reached c h p yes).2,read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [launchClose,forward,reasonArg,errorArg,requestArg,clockArg,
    slotArg,prepared,reasoned,localValue,marked,writeFlag,markReg,flagReg,write,phase,setReg,
    wordRegs,read_put_other,read_put,p.ptr]

theorem timerEntry (a : Node c.g.d) (g : Installation c) (yes : c.g.d.active) (r : Passed c s) :
    Quic.CloseTimer.RISCV64.Entry (placement c) (timer c (put s .PC c.g.d.close.timer)) := by
  have al : c.g.d.base.toNat % 16 = 0 := by
    rw [c.grants.loans.baseNat]
    have k : c.g.d.d.b.low.toNat % 16 = 0 := c.g.d.d.valid.aligned.2.2
    change (c.g.d.d.b.low.toNat + 16) % 16 = 0
    omega
  constructor
  · exact read_put _ _ _
  · exact (read_put_other _ _ _ _ (by decide)).trans r.slot
  · exact (read_put_other _ _ _ _ (by decide)).trans r.clock
  · exact (read_put_other _ _ _ _ (by decide)).trans r.sp
  · exact (read_put_other _ _ _ _ (by decide)).trans r.link
  · exact al
  · exact c.grants.loans.enough
  · exact resumeAlign c
  · exact g.timer_codeAlign
  · exact g.timerText.valid
  · exact g.timer_ptoLow
  · exact connExtent yes
  · exact a.clockSize
  · exact g.timer_contiguous
  · exact g.timer_separateWords
  · exact g.timer_keptSeparate
  · exact g.timer_connStack
  · exact a.separate yes
  · exact g.timer_clockStack
  · exact g.timer_ptoConn
  · exact g.timer_ptoStack
  · exact g.placed s r.kept.st

end Quic.OnClose.RVBody
