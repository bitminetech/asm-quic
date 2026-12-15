import Proofs.QuicOnCloseRISCV64After
import Expected.QuicOnCloseRISCV64Baseline
import Proofs.QuicOnCloseBaseline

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


def schedule : TracePlan := ⟨beginning c,bypassTrace c,activeTrace c,ending c⟩

theorem sameSchedule (b : Call) (h : Public c.g.d b.g.d) : schedule c = schedule b := by
  simp only [schedule,bypassTrace,activeTrace,beginning,testTrace,gateTrace,markTrace,argsTrace,ending,ev,List.map_cons,List.map_nil,
    Data.base,h.1,h.2.1.1,h.2.1.2.2.answer]

theorem short (h : Back c t es) :
    ((schedule c).direct es).length ≤ limit .linuxRV := by
  have bound : es.length ≤ Lookup.limit .linuxRV .connection := h.run.bound
  simp only [TracePlan.direct,schedule,limit,bypassTrace,beginning,testTrace,gateTrace,markTrace,argsTrace,ending,
    List.length_append,List.length_cons,List.length_nil,List.length_map]
  split <;> simp only [List.length_cons,List.length_nil,List.length_map] <;> omega

theorem long (h : Back c t es) :
    ((schedule c).head es).length + (schedule c).exit.length ≤
      32 + Lookup.limit .linuxRV .connection := by
  have bound : es.length ≤ Lookup.limit .linuxRV .connection := h.run.bound
  simp only [TracePlan.head,schedule,activeTrace,beginning,testTrace,gateTrace,markTrace,argsTrace,ending,
    List.length_append,List.length_cons,List.length_nil,List.length_map]
  omega

theorem separate (u : RAMMachine) :
    u.regs.get? .PC = some c.g.d.ret → u.regs.get? .PC = some c.g.d.close.base → False :=
  fun a b => c.grants.loans.closePC.2.2.2 (Option.some.inj (b.symm.trans a))

theorem finalStatus (r : Returning c s) : (finish c s).regs.get? .x10 = some status := by
  simp (disch := decide) only [finish,unwind,restore,write,phase,setReg,read_put_other,r.status,status]

end Quic.OnClose.RVBody
