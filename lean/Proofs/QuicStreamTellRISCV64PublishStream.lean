import Proofs.QuicStreamTellRISCV64StreamBack
import Proofs.QuicStreamTellRISCV64StreamExecute
import Proofs.QuicStreamTellListWrite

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

variable {record : Address} {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {inner : Load .linuxRV}

def streamLog (a : Invocation) (inner : Load .linuxRV) (j : NoticeSite) (rest : Children RAMMachine)
    (log : StreamLog) : List (Observation (streamChildren a inner rest).Log) :=
  ((handleSetupLog a.b j.handleSite ++ [callEvent a.b j.handleCall]).map Observation.step) ++
    [.nested .streamHandle (.inl log)]

theorem publishStream (e : Loaded l a) (z : StreamImage a inner) (rest : Children RAMMachine)
    (act : Active l a s (handleStart j.handleSite)) (ptr : RecordPointer j.handleSite s record)
    (source : HandleData a.b m q) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    ∃ log t, Route engine .linuxRV a.b (streamChildren a inner rest) (streamLog a inner j rest log) s t ∧
      Active l a t (callOffset j.handleCall + 4) ∧
      Installed .linuxRV a.b (Quic.StreamFree.Registered.written m (record+16) q.stream)
        (bytes a t) slots ∧ log.length ≤ 31 ∧
      (∃ u, StreamRun a inner j.index (record+16) u t log) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) := by
  obtain ⟨v,setup,args,mem,kept⟩ := setupHandle e act ptr
  have keep : Installed .linuxRV a.b m (bytes a v) slots := by rw [mem];exact bank
  have active := args.active
  rw [j.handleSiteCall] at active
  have dest : (a.b.child j.handleCall.kind).toNat % 4 = 0 := by rw [j.handleKind];exact z.aligned
  obtain ⟨step,launched⟩ := launch j.handleCall e active keep dest
  have ready := args.startStream e dst aligned launched
  obtain ⟨log,t,child,done,result,bound,run⟩ := ready.execute e z
    (source.preserve e.geometry (launched.bank.state e.geometry)) launched.bank rest
  obtain ⟨back,r19,r20,r21,r22,r23⟩ := args.backStream e launched done
  refine ⟨log,t,?_,back,result,bound,⟨_,run⟩,
    fun _ src => r19 _ (kept _ _ src (by decide) (by decide) (by decide)),
    fun _ src => r20 _ (kept _ _ src (by decide) (by decide) (by decide)),
    fun _ src => r21 _ (kept _ _ src (by decide) (by decide) (by decide)),
    fun _ src => r22 _ (kept _ _ src (by decide) (by decide) (by decide)),
    fun _ src => r23 _ (kept _ _ src (by decide) (by decide) (by decide))⟩
  exact (Route.block (c := streamChildren a inner rest) (setup.append step)
    ((handleSetupScope e j.handleSite).append (callScope e j.handleCall))).append child

theorem streamCost (a : Invocation) (inner : Load .linuxRV) (j : NoticeSite) (rest : Children RAMMachine)
    (log : StreamLog) (count : rest.Log → Nat) (bound : log.length ≤ 31) :
    cost (Sum.elim List.length count) (streamLog a inner j rest log) ≤ 35 := by
  change 1+(1+(1+(1+(log.length+0)))) ≤ 35
  omega

end Quic.StreamTell.RISCV64
