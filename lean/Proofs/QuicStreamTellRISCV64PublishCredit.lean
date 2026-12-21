import Proofs.QuicStreamTellRISCV64CreditBack
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

def creditLog (a : Invocation) (rest : Children RAMMachine) (log : CreditLog) :
    List (Observation (creditChildren a rest).Log) :=
  [.step (callEvent a.b .credit),.nested .credit (.inl log)]

theorem publishCredit (e : Loaded l a) (z : CreditImage a) (rest : Children RAMMachine)
    (act : Active l a s (callOffset .credit))
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (config : HasWord s 10 (a.b.arena+16))
    (connection : HasWord s 11 (a.b.connection))
    (stream : HasWord s 12 (a.b.stream))
    (view : Snapshot a.b m q state) (ok : Quic.StreamCredit.valid q.windows state.credit) :
    ∃ log t, Route engine .linuxRV a.b (creditChildren a rest) (creditLog a rest log) s t ∧
      Active l a t (callOffset .credit + 4) ∧
      Installed .linuxRV a.b (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        (bytes a t) (staged a) ∧ CreditSeen a q state log := by
  obtain ⟨path,launched⟩ := launch .credit e act bank z.aligned
  let u := callStep l.actualEntry (callOffset .credit) (a.b.child .credit) s
  have k : AtCredit a m u :=
    ⟨launched,config.callKeep (by decide),connection.callKeep (by decide),stream.callKeep (by decide)⟩
  have key := k.key e view
  obtain ⟨log,t,w,done⟩ := creditExec (a := a) (s := u) (k.granted e z view ok)
  have bytesEq := creditOutput e.geometry key done
  refine ⟨log,t,(Route.block path (callScope e .credit)).append (creditNested k rest w),
    creditBack e act k w key done,?_,⟨u,t,w,key⟩,done.bound⟩
  rw [bytesEq]
  exact k.launched.bank.credit e.geometry _

end Quic.StreamTell.RISCV64
