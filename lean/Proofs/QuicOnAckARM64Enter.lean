import Proofs.QuicOnAckARM64Count

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


def enterLog (a : Invocation os) :=
  (firstEvent a.b :: initLog os.profile a.b) ++
    setupLog a.b ++ gateLog a.b

theorem enter (e : Loaded l a) {q : Request}
    (input : Arguments a.b (bytes a.initial.mem) q) (c : Children Arm64.State) :
    ∃ s, Route engine os.profile a.b c ((enterLog a).map Observation.step) a.initial s ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem)
        (saved a.initial) ∧
      reg s 25 = 0 ∧ Active a q s (if q.count = 0 then 836 else 60) := by
  obtain ⟨u,v,initial,body,bank,extra,act⟩ := setup e input c
  obtain ⟨s,last,done⟩ := gate e act bank extra
  unfold enterLog
  rw [List.map_append,List.map_append,List.map_cons]
  exact ⟨s,.append (.append initial (.block body (setupScope e))) (.block last (gateScope e)),done⟩

theorem ending {q : Request} (act : Active a q s 836)
    (bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)) :
    Ending a s :=
  ⟨act.frame,act.live,act.pc,act.sp,⟨act.vectors,act.platform⟩,bank⟩

def emptyLog (a : Invocation os) := enterLog a ++ endLog os a.b

theorem emptyBudget (a : Invocation os) : (emptyLog a).length ≤ 48 := by
  simp [emptyLog,enterLog,initLog,setupLog,gateLog,endLog,successLog,restoreLog]

theorem empty (e : Loaded l a) {q : Request}
    (input : Arguments a.b (bytes a.initial.mem) q) (zero : q.count = 0) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((emptyLog a).map Observation.step) a.initial t ∧
      First engine os.profile a.b c a.initial t ∧
      (∀ u, First engine os.profile a.b c a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 0 ∧ Framed a t ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        (bytes t.mem) v.toNat = (bytes a.initial.mem) v.toNat := by
  obtain ⟨s,start,bank,_,act⟩ := enter e input c
  rw [if_pos zero] at act
  have savedWords : Saved os.profile a.b (bytes s.mem) (saved a.initial) :=
    bank.saved (xs := [])
  obtain ⟨t,last,abi,status,frame,same⟩ := finish e (ending act savedWords) c
  have route : Route engine os.profile a.b c ((emptyLog a).map Observation.step) a.initial t := by
    rw [emptyLog,List.map_append]
    exact .append start last
  obtain ⟨run,only⟩ := route.complete e.geometry.separate deterministic (congrArg some abi.1)
  exact ⟨t,route,run,only,abi,status,frame,by rw [same];exact bank.outside⟩

end Quic.OnAck.ARM64
