import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellRISCV64Fill

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def appendLog (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (count n : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  ((fillLog a.b j ++ [callEvent a.b j.actionCall]).map Observation.step) ++
    [.nested .action (.inl (actionTrace a j.index count n))]

theorem publishAction (e : Loaded l a) (z : ActionImage a) (rest : Children RAMMachine)
    (act : Active l a s (fillStart j)) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (space : ActionSpace .linuxRV slots) (ready : ListReady a.b m count n)
    (tag : HasWord s 10 kind)
    (len : HasWord s 11 (BitVec.ofNat 64 n)) :
    ∃ t, Route engine .linuxRV a.b (actionChildren a rest) (appendLog a j rest count n) s t ∧
      Active l a t (callOffset j.actionCall + 4) ∧
      HasWord t 10 0 ∧
      Installed .linuxRV a.b (posted a.b m kind count n) (bytes a t)
        ((actionOut .linuxRV,BitVec.ofNat 64 (24+count))::slots) ∧
      (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) := by
  obtain ⟨v,setup,args,held,s19,s20,s21,s22,s23⟩ := fillAction e act bank space tag len
  have dest : (a.b.child j.actionCall.kind).toNat % 4 = 0 := by rw [j.actionKind];exact z.aligned
  obtain ⟨step,launched⟩ := launch j.actionCall e args.active held dest
  have entry := args.start e launched
  have data := launched.bank.actionData e.geometry ready
  have saved := launched.bank.forget (slots := slots) (by
    intro pair mem
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  obtain ⟨t,child,bound,done,result⟩ := entry.execute e z data saved space.out rest
  obtain ⟨back,r19,r20,r21,r22,r23⟩ := args.back e launched done
  refine ⟨t,?_,back,done.value,result,bound,
    fun _ src => r19 _ (s19 _ src),
    fun _ src => r20 _ (s20 _ src),
    fun _ src => r21 _ (s21 _ src),
    fun _ src => r22 _ (s22 _ src),
    fun _ src => r23 _ (s23 _ src)⟩
  exact (Route.block (c := actionChildren a rest) (setup.append step)
    ((fillScope e j).append (callScope e j.actionCall))).append child

theorem appendCost (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (count n : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2)) :
    cost (Sum.elim List.length weight) (appendLog a j rest count n) ≤ 25 + 4 * (n / 8 - 2) := by
  change 1+(1+(1+(1+(1+(1+((actionTrace a j.index count n).length+0)))))) ≤ _
  omega

end Quic.StreamTell.RISCV64
