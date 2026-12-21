import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellARM64Fill

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def appendLog (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (count n : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  ((fillLog os.profile a.b j ++ [callEvent a.b j.actionCall]).map Observation.step) ++
    [.nested .action (.inl (actionTrace a j.index count n))]

theorem publishAction (e : Loaded l a) (z : ActionImage a) (rest : Children Arm64.State)
    (act : Active a s (fillStart j)) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (space : ActionSpace os.profile slots) (ready : ListReady a.b m count n)
    (tag : reg s 0 = kind)
    (len : reg s 1 = (BitVec.ofNat 64 n)) :
    ∃ t, Route engine os.profile a.b (actionChildren a rest) (appendLog a j rest count n) s t ∧
      Active a t (callOffset j.actionCall + 4) ∧
      reg t 0 = 0 ∧
      Installed os.profile a.b (posted a.b m kind count n) (bytes t.mem)
        ((actionOut os.profile,BitVec.ofNat 64 (24+count))::slots) ∧
      (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  obtain ⟨v,setup,args,held,s21,s22,s23,s24,s25⟩ := fillAction e act bank space tag len
  obtain ⟨step,launched⟩ := launch j.actionCall e args.active held
  have entry := args.start e launched
  have data := launched.bank.actionData e.geometry ready
  have saved := launched.bank.forget (slots := slots) (by
    intro pair mem
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  obtain ⟨t,child,bound,done,result⟩ := entry.execute e z data saved space.out rest
  obtain ⟨back,r21,r22,r23,r24,r25⟩ := args.back e launched done
  refine ⟨t,?_,back,done.value,result,bound,
    r21.trans s21,
    r22.trans s22,
    r23.trans s23,
    r24.trans s24,
    r25.trans s25⟩
  exact (Route.block (c := actionChildren a rest) (setup.append step)
    ((fillScope e j).append (callScope e j.actionCall))).append child

theorem appendCost (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (count n : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2)) :
    cost (Sum.elim List.length weight) (appendLog a j rest count n) ≤ 25 + 4 * (n / 8 - 2) := by
  change 1+(1+(1+(1+(1+(1+((actionTrace a j.index count n).length+0)))))) ≤ _
  omega

end Quic.StreamTell.ARM64
