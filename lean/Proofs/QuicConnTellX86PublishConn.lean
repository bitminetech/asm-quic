import Proofs.QuicConnTellX86ConnBack
import Proofs.QuicConnTellListWrite

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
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

variable {record : Address} {slots : List (Nat × Address)}

variable {q : Request} {closing : Bool} {t : Cpu} {es : ConnHandleLog}

def connLog (closing : Bool) (a : Invocation os) (rest : Children Cpu) (log : ConnHandleLog) :
    List (Observation (connChildren a rest).Log) :=
  ((handleSetupLog a.b closing ++ [callEvent os.profile a.b (handleCall closing)]).map Observation.step) ++
    [.nested .connHandle (.inl log)]

theorem publishConn (e : Loaded l a) (z : ConnImage a) (rest : Children Cpu)
    (act : Active a s (handleStart closing)) (ptr : s.regs.rbp = record)
    (source : HandleData a.b m q) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    ∃ log t, Route engine os.profile a.b (connChildren a rest) (connLog closing a rest log) s t ∧
      Active a t (callOffset (handleCall closing) + 5) ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (Quic.StreamFree.Registered.written m (record+16) q.connection)
        (bytes t.mem) slots ∧ log.length ≤ 13 ∧ ∃ u, ConnSeen closing a (record+16) u t log := by
  obtain ⟨v,setup,args,mem,kept⟩ := setupHandle (closing := closing) (record := record) e act ptr
  have keep : Installed os.profile a.b m (bytes v.mem) slots := by rw [mem];exact bank
  have dest : canonical (a.b.child (handleCall closing).kind) = true := by
    rw [handleKind]
    apply (z.executable _ _).2
    change _ ≤ _ ∧ _ < _ + 40
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide)⟩
  obtain ⟨step,launched⟩ := launch (handleCall closing) e args.active keep dest
  have ready := args.startConn e dst aligned launched
  obtain ⟨log,t,child,done,seen⟩ := ready.execute e z
    (source.preserve e.geometry (launched.bank.state e.geometry)) rest
  obtain ⟨back,recPtr⟩ := args.backConn e launched done
  have result := launched.bank.writeList e.geometry dst done.written
  refine ⟨log,t,?_,back,?_,result,done.bound,_,seen⟩
  · exact (Route.block (c := connChildren a rest) (setup.append step)
      ((handleSetupScope e closing).append (callScope e (handleCall closing)))).append child
  · exact recPtr.trans kept

theorem connCost (a : Invocation os) (rest : Children Cpu)
    (log : ConnHandleLog) (count : rest.Log → Nat) (bound : log.length ≤ 13) :
    cost (Sum.elim List.length count) (connLog closing a rest log) ≤ 17 := by
  change 1+(1+(1+(1+(log.length+0)))) ≤ 17
  omega

end Quic.ConnTell.X86_64
