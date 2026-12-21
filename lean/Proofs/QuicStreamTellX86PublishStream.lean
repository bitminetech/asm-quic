import Proofs.QuicStreamTellX86StreamBack
import Proofs.QuicStreamTellX86StreamExecute
import Proofs.QuicStreamTellListWrite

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

variable {record : Address} {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {inner : Load os.profile}

def streamLog (a : Invocation os) (inner : Load os.profile) (j : NoticeSite) (rest : Children Cpu)
    (log : StreamLog) : List (Observation (streamChildren a inner rest).Log) :=
  ((handleSetupLog a.b j.handleSite ++ [callEvent os.profile a.b j.handleCall]).map Observation.step) ++
    [.nested .streamHandle (.inl log)]

theorem publishStream (e : Loaded l a) (z : StreamImage a inner) (rest : Children Cpu)
    (act : Active a s (handleStart j.handleSite)) (ptr : RecordPointer j.handleSite s record)
    (source : HandleData a.b m q) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    ∃ log t, Route engine os.profile a.b (streamChildren a inner rest) (streamLog a inner j rest log) s t ∧
      Active a t (callOffset j.handleCall + 5) ∧
      Installed os.profile a.b (Quic.StreamFree.Registered.written m (record+16) q.stream)
        (bytes t.mem) slots ∧ log.length ≤ 31 ∧
      (∃ u, StreamRun a inner j.index (record+16) u t log) ∧
      t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 := by
  obtain ⟨v,setup,args,mem,s12,s13⟩ := setupHandle e act ptr
  have keep : Installed os.profile a.b m (bytes v.mem) slots := by rw [mem];exact bank
  have active := args.active
  rw [j.handleSiteCall] at active
  have dest : canonical (a.b.child j.handleCall.kind) = true := by
    rw [j.handleKind]
    apply (z.exec _ (.inl _)).2
    change _ ≤ _ ∧ _ < _ + 48
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide)⟩
  obtain ⟨step,launched⟩ := launch j.handleCall e active keep dest
  have ready := args.startStream e dst aligned launched
  obtain ⟨log,t,child,done,result,bound,run⟩ := ready.execute e z
    (source.preserve e.geometry (launched.bank.state e.geometry)) launched.bank rest
  obtain ⟨back,r12,r13⟩ := args.backStream e launched done
  refine ⟨log,t,?_,back,result,bound,⟨_,run⟩,
    r12.trans s12,
    r13.trans s13⟩
  exact (Route.block (c := streamChildren a inner rest) (setup.append step)
    ((handleSetupScope e j.handleSite).append (callScope e j.handleCall))).append child

theorem streamCost (a : Invocation os) (inner : Load os.profile) (j : NoticeSite) (rest : Children Cpu)
    (log : StreamLog) (count : rest.Log → Nat) (bound : log.length ≤ 31) :
    cost (Sum.elim List.length count) (streamLog a inner j rest log) ≤ 35 := by
  change 1+(1+(1+(1+(log.length+0)))) ≤ 35
  omega

end Quic.StreamTell.X86_64
