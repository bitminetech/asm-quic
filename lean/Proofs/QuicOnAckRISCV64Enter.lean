import Proofs.QuicOnAckRISCV64Count

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


def enterLog (a : Invocation) :=
  (observe a.b.entry 0 a.initial :: initLog a.b) ++
    setupLog a.b ++ gateLog a.b

theorem enter (e : Loaded l a) {q : Request}
    (input : Arguments a.b (bytes a a.initial) q) (c : Children RAMMachine) :
    ∃ s, Route engine .linuxRV a.b c ((enterLog a).map Observation.step) a.initial s ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a s)
        (saved a.initial) ∧
      HasWord s 23 0 ∧ Active l a q s (if q.count = 0 then 720 else 54) := by
  obtain ⟨u,v,initial,body,bank,act⟩ := setup e input c
  obtain ⟨s,last,done⟩ := gate e act bank
  unfold enterLog
  rw [List.map_append,List.map_append,List.map_cons]
  exact ⟨s,.append (.append initial (.block body (setupScope e))) (.block last (gateScope e)),done⟩

theorem ending {q : Request} (act : Active l a q s 720)
    (bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)) :
    Ending l a s :=
  ⟨act.atSite,act.sp,bank⟩

def emptyLog (a : Invocation) := enterLog a ++ endLog a.b

theorem emptyBudget (a : Invocation) : (emptyLog a).length ≤ 48 := by
  simp [emptyLog,enterLog,initLog,setupLog,gateLog,endLog,successLog,restoreLog]

theorem empty (e : Loaded l a) {q : Request}
    (input : Arguments a.b (bytes a a.initial) q) (zero : q.count = 0) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((emptyLog a).map Observation.step) a.initial t ∧
      First engine .linuxRV a.b c a.initial t ∧
      (∀ u, First engine .linuxRV a.b c a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 0 ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        (bytes a t) v.toNat = (bytes a a.initial) v.toNat := by
  obtain ⟨s,start,bank,_,act⟩ := enter e input c
  rw [if_pos zero] at act
  have savedWords : Saved .linuxRV a.b (bytes a s) (saved a.initial) :=
    bank.saved (xs := [])
  obtain ⟨t,last,abi,status,same⟩ := finish e (ending act savedWords) c
  have route : Route engine .linuxRV a.b c ((emptyLog a).map Observation.step) a.initial t := by
    rw [emptyLog,List.map_append]
    exact .append start last
  obtain ⟨run,only⟩ := route.complete e.geometry.separate deterministic (abi.1)
  exact ⟨t,route,run,only,abi,status,by rw [same];exact bank.outside⟩

end Quic.OnAck.RISCV64
