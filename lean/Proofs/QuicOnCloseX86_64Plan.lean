import Proofs.QuicOnCloseX86_64After
import Expected.QuicOnCloseX86_64Baseline
import Proofs.QuicOnCloseBaseline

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


def schedule : TracePlan := ⟨setup c.d,bypassTrace c,activeTrace c,ending c⟩

theorem sameSchedule (b : Call os) (h : Public c.d b.d) : schedule c = schedule b := by
  simp only [schedule,bypassTrace,activeTrace,setup,testTrace,gateTrace,changesTrace,reasonTrace,argsTrace,ending,Data.flagAddr,Data.conn,
    Data.base,h.1,h.2.1.1,h.2.1.2.2.answer]

theorem short (h : Back c t es) :
    ((schedule c).direct es).length ≤ limit os.profile := by
  have bound : es.length ≤ Lookup.limit os.profile .connection := h.run.bound
  simp only [TracePlan.direct,schedule,limit,bypassTrace,setup,testTrace,gateTrace,changesTrace,reasonTrace,argsTrace,ending,
    List.length_append,List.length_cons,List.length_nil,List.length_map]
  split <;> simp only [List.length_cons,List.length_nil,List.length_map] <;> omega

theorem long (h : Back c t es) :
    ((schedule c).head es).length + (schedule c).exit.length ≤
      32 + Lookup.limit os.profile .connection := by
  have bound : es.length ≤ Lookup.limit os.profile .connection := h.run.bound
  simp only [TracePlan.head,schedule,activeTrace,setup,testTrace,gateTrace,changesTrace,reasonTrace,argsTrace,ending,
    List.length_append,List.length_cons,List.length_nil,List.length_map]
  omega

theorem separate (u : Cpu) :
    u.rip = c.d.ret → u.rip = c.d.close.base → False :=
  fun a b => c.loans.closePC.2.2.2 (b.symm.trans a)

theorem finalStatus (r : Returning c s) : some (finish c s).regs.rax = some status := by
  exact congrArg some r.result

end Quic.OnClose.X86_64
