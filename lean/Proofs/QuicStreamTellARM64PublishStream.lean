import Proofs.QuicStreamTellARM64StreamBack
import Proofs.QuicStreamTellARM64StreamExecute
import Proofs.QuicStreamTellListWrite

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

variable {record : Address} {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {inner : Load os.profile}

def streamLog (a : Invocation os) (inner : Load os.profile) (j : NoticeSite) (rest : Children Arm64.State)
    (log : StreamLog) : List (Observation (streamChildren a inner rest).Log) :=
  ((handleSetupLog a.b j.handleSite ++ [callEvent a.b j.handleCall]).map Observation.step) ++
    [.nested .streamHandle (.inl log)]

theorem publishStream (e : Loaded l a) (z : StreamImage a inner) (rest : Children Arm64.State)
    (act : Active a s (handleStart j.handleSite)) (ptr : RecordPointer j.handleSite s record)
    (source : HandleData a.b m q) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    ∃ log t, Route engine os.profile a.b (streamChildren a inner rest) (streamLog a inner j rest log) s t ∧
      Active a t (callOffset j.handleCall + 4) ∧
      Installed os.profile a.b (Quic.StreamFree.Registered.written m (record+16) q.stream)
        (bytes t.mem) slots ∧ log.length ≤ 31 ∧
      (∃ u, StreamRun a inner j.index (record+16) u t log) ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  obtain ⟨v,setup,args,mem,s21,s22,s23,s24,s25⟩ := setupHandle e act ptr
  have keep : Installed os.profile a.b m (bytes v.mem) slots := by rw [mem];exact bank
  have active := args.active
  rw [j.handleSiteCall] at active
  obtain ⟨step,launched⟩ := launch j.handleCall e active keep
  have ready := args.startStream e dst aligned launched
  obtain ⟨log,t,child,done,result,bound,run⟩ := ready.execute e z
    (source.preserve e.geometry (launched.bank.state e.geometry)) launched.bank rest
  obtain ⟨back,r21,r22,r23,r24,r25⟩ := args.backStream e launched done
  refine ⟨log,t,?_,back,result,bound,⟨_,run⟩,
    r21.trans s21,
    r22.trans s22,
    r23.trans s23,
    r24.trans s24,
    r25.trans s25⟩
  exact (Route.block (c := streamChildren a inner rest) (setup.append step)
    ((handleSetupScope e j.handleSite).append (callScope e j.handleCall))).append child

theorem streamCost (a : Invocation os) (inner : Load os.profile) (j : NoticeSite) (rest : Children Arm64.State)
    (log : StreamLog) (count : rest.Log → Nat) (bound : log.length ≤ 31) :
    cost (Sum.elim List.length count) (streamLog a inner j rest log) ≤ 35 := by
  change 1+(1+(1+(1+(log.length+0)))) ≤ 35
  omega

end Quic.StreamTell.ARM64
