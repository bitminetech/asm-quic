import Proofs.QuicStreamTellARM64SchedulePair
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellRemaining
import Proofs.QuicStreamTellRetained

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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

structure LoopExit (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : Arm64.State) (log : ReceiveLog rest.Log) (t : Arm64.State)
    (dst : Bytes) (out : Quic.StreamTell.State) (post : Shape) (more : Bool) : Prop where
  route : Route engine os.profile a.b (receiveChildren a inner rest) log s t
  changes : ReceiveChanges a.b.layout a.b.extent q (localBytes a.b m) state (localBytes a.b dst) out more
  trace : schedule a inner rest q.mask (state.queue.map Segment.mask) state.mask top log out.mask post more
  bound : ∀ weight : rest.Log → Nat, cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))))) log ≤ allowance state.queue
  continueAt : more = true → Active a t finalPC ∧
    Installed os.profile a.b dst (bytes t.mem) (staged a) ∧ LoopReady a.b initial dst start q out tx post
  stopAt : more = false → restores a t ∧ reg t 0 = 0 ∧ Unchanged os.profile a.b dst (bytes t.mem) ∧
    PublishedList a.b initial dst start q out ∧ Snapshot a.b dst q out ∧ Front a.b dst out

def LoopResult (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (s : Arm64.State) :=
  ∃ log t dst out post more, LoopExit a inner rest initial m start q state tx top s log t dst out post more

theorem runEmpty (e : Loaded l a)
    (act : Active a s receivePC) (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) (queue : state.queue = []) :
    LoopResult a inner rest initial m start q state tx top s := by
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
    (act : Active a s receivePC) (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (queue : state.queue = x::xs) (gap : x.offset ≠ state.credit.stream.consumed.toNat) :
    LoopResult a inner rest initial m start q state tx top s := by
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

theorem exitShort (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children Arm64.State)
    (act : Active a s receivePC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a.initial.mem)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (small : room q state < 40) :
    LoopResult a inner rest initial m start q state tx top s := by
  obtain ⟨rs,t,path,abi,status,out,checked⟩ := runShort e z rest act bank ok reserve queue pos small
  refine ⟨_,t,m,state,top,false,path,.short queue pos small,?_,?_,by simp,
    fun _ => ⟨abi,status,out,ok.list,ok.fields,ok.front⟩⟩
  · rw [queue,List.map_cons,schedule,if_neg (show ¬ x.mask.offset ≠ state.mask.credit.stream.consumed.toNat
      from fun ne => ne pos),roomMask,if_pos small]
    exact ⟨⟨rs,checked,shortLogSame rfl rfl rs⟩,rfl,rfl,rfl⟩
  · intro weight
    rw [queue,allowanceCons]
    exact Nat.le_trans (shortBound a inner rest x rs checked weight) (by omega)

end Quic.StreamTell.ARM64
