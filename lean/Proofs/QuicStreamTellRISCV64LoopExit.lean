import Proofs.QuicStreamTellRISCV64SchedulePair
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellRemaining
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

structure LoopExit (l : Load .linuxRV) (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : RAMMachine) (log : ReceiveLog rest.Log) (t : RAMMachine)
    (dst : Bytes) (out : Quic.StreamTell.State) (post : Shape) (more : Bool) : Prop where
  route : Route engine .linuxRV a.b (receiveChildren a inner rest) log s t
  changes : ReceiveChanges a.b.layout a.b.extent q (localBytes a.b m) state (localBytes a.b dst) out more
  trace : schedule a inner rest q.mask (state.queue.map Segment.mask) state.mask top log out.mask post more
  bound : ∀ weight : rest.Log → Nat, cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))))) log ≤ allowance state.queue
  continueAt : more = true → Active l a t finalPC ∧
    Installed .linuxRV a.b dst (bytes a t) (staged a) ∧ LoopReady a.b initial dst start q out tx post
  stopAt : more = false → restores a t ∧ HasWord t 10 0 ∧ Unchanged .linuxRV a.b dst (bytes a t) ∧
    PublishedList a.b initial dst start q out ∧ Snapshot a.b dst q out ∧ Front a.b dst out

def LoopResult (l : Load .linuxRV) (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : RAMMachine) :=
  ∃ log t dst out post more, LoopExit l a inner rest initial m start q state tx top s log t dst out post more

theorem runEmpty (e : Loaded l a)
    (act : Active l a s receivePC) (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) (queue : state.queue = []) :
    LoopResult l a inner rest initial m start q state tx top s := by
  obtain ⟨t,path,next,stored⟩ := emptyFront e act ok.front queue bank
  refine ⟨_,t,m,state,top,true,.block path (headScope e),.empty queue,?_,?_,
    fun _ => ⟨next,stored,ok⟩,by simp⟩
  · rw [queue,List.map_nil,schedule]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro weight
    erw [costSteps]
    rw [queue]
    simp [allowance,headLog]

theorem runGap (e : Loaded l a)
    (act : Active l a s receivePC) (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (queue : state.queue = x::xs) (gap : x.offset ≠ state.credit.stream.consumed.toNat) :
    LoopResult l a inner rest initial m start q state tx top s := by
  obtain ⟨t,path,next,stored,_,_⟩ := inspectFront e act ok.front queue bank
  rw [if_neg gap] at next
  have span := ok.front.span x (by rw [queue];exact List.mem_cons_self)
  refine ⟨_,t,m,state,top,true,.block path (inspectScope e span),.gap queue gap,?_,?_,
    fun _ => ⟨next,stored,ok⟩,by simp⟩
  · rw [queue,List.map_cons,schedule,if_pos (show x.mask.offset ≠ state.mask.credit.stream.consumed.toNat from gap)]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro weight
    erw [costSteps]
    rw [queue,allowanceCons]
    simp only [inspectLog,gapLog,headLog,List.length_append,List.length_cons,List.length_nil]
    omega

theorem exitShort (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (small : room q state < 40) :
    LoopResult l a inner rest initial m start q state tx top s := by
  obtain ⟨rs,t,path,abi,status,out,checked⟩ := runShort e z rest act bank ok reserve queue pos small
  refine ⟨_,t,m,state,top,false,path,.short queue pos small,?_,?_,by simp,
    fun _ => ⟨abi,status,out,ok.list,ok.fields,ok.front⟩⟩
  · rw [queue,List.map_cons,schedule,if_neg (show ¬ x.mask.offset ≠ state.mask.credit.stream.consumed.toNat
      from fun ne => ne pos),roomMask,if_pos small]
    exact ⟨⟨rs,checked,shortLogSame rfl rfl rs⟩,rfl,rfl,rfl⟩
  · intro weight
    rw [queue,allowanceCons]
    exact Nat.le_trans (shortBound a inner rest x rs checked weight) (by omega)

end Quic.StreamTell.RISCV64
