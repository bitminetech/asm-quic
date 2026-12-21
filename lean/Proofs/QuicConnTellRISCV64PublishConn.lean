import Proofs.QuicConnTellRISCV64ConnBack
import Proofs.QuicConnTellListWrite

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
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

variable {record : Address} {slots : List (Nat × Address)}

variable {q : Request} {closing : Bool} {t : RAMMachine} {es : ConnHandleLog}

def connLog (closing : Bool) (a : Invocation) (rest : Children RAMMachine) (log : ConnHandleLog) :
    List (Observation (connChildren a rest).Log) :=
  ((handleSetupLog a.b closing ++ [callEvent a.b (handleCall closing)]).map Observation.step) ++
    [.nested .connHandle (.inl log)]

theorem publishConn (e : Loaded l a) (z : ConnImage a) (rest : Children RAMMachine)
    (act : Active l a s (handleStart closing)) (ptr : HasWord s 18 record)
    (source : HandleData a.b m q) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    ∃ log t, Route engine .linuxRV a.b (connChildren a rest) (connLog closing a rest log) s t ∧
      Active l a t (callOffset (handleCall closing) + 4) ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (Quic.StreamFree.Registered.written m (record+16) q.connection)
        (bytes a t) slots ∧ log.length ≤ 13 ∧ ∃ u, ConnSeen closing a (record+16) u t log := by
  obtain ⟨v,setup,args,mem,kept⟩ := setupHandle (closing := closing) (record := record) e act ptr
  have keep : Installed .linuxRV a.b m (bytes a v) slots := by rw [mem];exact bank
  obtain ⟨step,launched⟩ := launch (handleCall closing) e args.active keep (by rw [handleKind];exact z.aligned)
  have ready := args.startConn e dst aligned launched
  obtain ⟨log,t,child,done,seen⟩ := ready.execute e z
    (source.preserve e.geometry (launched.bank.state e.geometry)) rest
  obtain ⟨back,recPtr⟩ := args.backConn e dst aligned launched done
  have result := launched.bank.writeList e.geometry dst done.written
  refine ⟨log,t,?_,back,?_,result,done.bound,_,seen⟩
  · exact (Route.block (c := connChildren a rest) (setup.append step)
      ((handleSetupScope e closing).append (callScope e (handleCall closing)))).append child
  · exact recPtr _ kept

theorem connCost (a : Invocation) (rest : Children RAMMachine)
    (log : ConnHandleLog) (count : rest.Log → Nat) (bound : log.length ≤ 13) :
    cost (Sum.elim List.length count) (connLog closing a rest log) ≤ 17 := by
  change 1+(1+(1+(1+(log.length+0)))) ≤ 17
  omega

end Quic.ConnTell.RISCV64
