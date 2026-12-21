import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellX86Fill

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def appendLog (a : Invocation os) (j : NoticeSite) (rest : Children Cpu) (count n : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  ((fillLog os.profile a.b j ++ [callEvent os.profile a.b j.actionCall]).map Observation.step) ++
    [.nested .action (.inl (actionTrace a j.index count n))]

theorem publishAction (e : Loaded l a) (z : ActionImage a) (rest : Children Cpu)
    (act : Active a s (fillStart j)) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (space : ActionSpace os.profile slots) (ready : ListReady a.b m count n)
    (tag : s.regs.rdi = kind)
    (len : s.regs.rsi = (BitVec.ofNat 64 n)) :
    ∃ t, Route engine os.profile a.b (actionChildren a rest) (appendLog a j rest count n) s t ∧
      Active a t (callOffset j.actionCall + 5) ∧
      t.regs.rax = 0 ∧
      Installed os.profile a.b (posted a.b m kind count n) (bytes t.mem)
        ((actionOut os.profile,BitVec.ofNat 64 (24+count))::slots) ∧
      (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 := by
  obtain ⟨v,setup,args,held,s12,s13⟩ := fillAction e act bank space tag len
  have dest : canonical (a.b.child j.actionCall.kind) = true := by
    rw [j.actionKind]
    have h := (z.image 0 (by decide)).2.2
    simpa [Action.Registered.address] using h
  obtain ⟨step,launched⟩ := launch j.actionCall e args.active held dest
  have entry := args.start e launched
  have data := launched.bank.actionData e.geometry ready
  have saved := launched.bank.forget (slots := slots) (by
    intro pair mem
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  obtain ⟨t,child,bound,done,result⟩ := entry.execute e z data saved space.out rest
  obtain ⟨back,r12,r13⟩ := args.back e launched done
  refine ⟨t,?_,back,done.value,result,bound,
    r12.trans s12,
    r13.trans s13⟩
  exact (Route.block (c := actionChildren a rest) (setup.append step)
    ((fillScope e j).append (callScope e j.actionCall))).append child

theorem appendCost (a : Invocation os) (j : NoticeSite) (rest : Children Cpu) (count n : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2)) :
    cost (Sum.elim List.length weight) (appendLog a j rest count n) ≤ 25 + 4 * (n / 8 - 2) := by
  change 1+(1+(1+(1+(1+(1+((actionTrace a j.index count n).length+0)))))) ≤ _
  omega

end Quic.StreamTell.X86_64
