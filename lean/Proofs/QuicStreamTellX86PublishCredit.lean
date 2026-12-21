import Proofs.QuicStreamTellX86CreditBack
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

def creditLog (a : Invocation os) (rest : Children Cpu) (log : CreditLog) :
    List (Observation (creditChildren a rest).Log) :=
  [.step (callEvent os.profile a.b .credit),.nested .credit (.inl log)]

theorem publishCredit (e : Loaded l a) (z : CreditImage a) (rest : Children Cpu)
    (act : Active a s (callOffset .credit))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (config : s.regs.rdi = a.b.arena+16)
    (connection : s.regs.rsi = a.b.connection)
    (stream : s.regs.rdx = a.b.stream)
    (view : Snapshot a.b m q state) (ok : Quic.StreamCredit.valid q.windows state.credit) :
    ∃ log t, Route engine os.profile a.b (creditChildren a rest) (creditLog a rest log) s t ∧
      Active a t (callOffset .credit + 5) ∧
      Installed os.profile a.b (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        (bytes t.mem) (staged a) ∧ CreditSeen a q state log := by
  have dest : canonical (a.b.child .credit) = true := by
    apply (z.executable _ _).2
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> change 0 < 169 <;> decide)⟩
  obtain ⟨path,launched⟩ := launch .credit e act bank dest
  let u := invoke a.b .credit s
  have k : AtCredit a m u :=
    ⟨launched,config,connection,stream⟩
  have key := k.key e view
  obtain ⟨log,t,w,done⟩ := creditExec (a := a) (s := u) (k.granted e z view ok)
  have bytesEq := creditOutput e.geometry key done
  refine ⟨log,t,(Route.block path (callScope e .credit)).append (creditNested k rest w),
    creditBack e act k w key done,?_,⟨u,t,w,key⟩,done.bound⟩
  rw [bytesEq]
  exact k.launched.bank.credit e.geometry _

end Quic.StreamTell.X86_64
