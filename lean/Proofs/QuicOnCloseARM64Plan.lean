import Proofs.QuicOnCloseARM64After
import Expected.QuicOnCloseARM64Baseline
import Proofs.QuicOnCloseBaseline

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

theorem separate (u : State) :
    u.pc = c.d.ret → u.pc = c.d.close.base → False :=
  fun a b => c.loans.closePC.2.2.2 (b.symm.trans a)

theorem finalStatus (r : Returning c s) : some (reg (finish c s) 0) = some status := by
  exact congrArg some r.result

end Quic.OnClose.ARM64
