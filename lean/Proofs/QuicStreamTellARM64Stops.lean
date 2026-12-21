import Proofs.QuicStreamTellBoundParts
import Proofs.QuicStreamTellARM64Iteration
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

def shortLog (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (x : Segment) (rs : RoomLog) :=
  ((inspectLog a.b x).map Observation.step ++ decisionLog a .data
    (actionChildren a (bothChildren a inner (copyChildren a (heapChildren a rest)))) rs) ++ (finishZeroLog os.profile a.b).map Observation.step

theorem zeroLength (b : Buffers) :
    (finishZeroLog os.profile b).length ≤ 24 := by
  simp [finishZeroLog,zeroLog,publishLog,restoreLog]

theorem shortBound (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (x : Segment) (rs : RoomLog) (seen : CheckedRoom a .data rs) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))))) (shortLog a inner rest x rs) ≤ 53 := by
  have h1 : (inspectLog a.b x).length ≤ 10 := by simp [inspectLog,headLog,gapLog]
  have h2 := decisionCost a .data (actionChildren a (bothChildren a inner (copyChildren a (heapChildren a rest)))) rs (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))))) seen
  have h3 := zeroLength (os := os) a.b
  exact costWrapped _ _ _ _ h1 h2 h3

theorem runShort (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children Arm64.State)
    (act : Active a s receivePC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a.initial.mem)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (small : room q state < 40) :
    ∃ rs t, Route engine os.profile a.b (receiveChildren a inner rest)
        (shortLog a inner rest x rs) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Unchanged os.profile a.b m (bytes t.mem) ∧ CheckedRoom a .data rs := by
  obtain ⟨rs,u,path,next,stored,_,_,_,seen⟩ :=
    dataSpace e z.notice.room (actionChildren a (bothChildren a inner (copyChildren a (heapChildren a rest)))) act ok.front queue pos
      ok.list.source bank
      (by rw [reserve];cases os <;> exact List.mem_cons_self)
      (by cases os <;> simp [staged,initialSlots,saved,sharedOffset] <;> decide)
  rw [checkedPC,if_pos (show room q state < requiredSpace .data from small)] at next
  obtain ⟨t,tail,abi,status,out⟩ := throughZero e (receiveChildren a inner rest) next stored
  exact ⟨rs,t,path.append tail,abi,status,out,seen⟩

def partialLog (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (x : Segment) (count r : Nat) (rs : RoomLog) (ys : StreamLog) :=
  deliveredLog a inner (heapChildren a rest) x count r rs ys ++
    (retainLog os.profile a.b x (portion r x.data.length)).map Observation.step

theorem retainLength (b : Buffers) (x : Segment) (n : Nat) :
    (retainLog os.profile b x n).length ≤ 48+6*(x.data.length-n) := by
  have := zeroLength (os := os) b
  simp only [retainLog,shortenLog,slideLog,pointersLog,compactLog,jumpZeroLog,shiftCost,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem runPartial (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children Arm64.State)
    (act : Active a s receivePC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a.initial.mem)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (enough : 40 ≤ room q state) (lt : selectedSize q state x < x.data.length) :
    let n := selectedSize q state x
    let post := remainder a.b m q state x
    let out := remaining state x xs n
    ∃ rs ys t, Route engine os.profile a.b (receiveChildren a inner rest)
        (partialLog a inner rest x state.count (room q state) rs ys) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Unchanged os.profile a.b post (bytes t.mem) ∧
      PublishedList a.b initial post start q out ∧ Snapshot a.b post q out ∧ Front a.b post out ∧
      CheckedRoom a .data rs ∧ DataSeen a inner state.count n ys ∧
      ∀ weight : rest.Log → Nat, cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))))))
        (partialLog a inner rest x state.count (room q state) rs ys) ≤ 228+8*x.data.length := by
  intro n post out
  obtain ⟨rs,ys,u,d⟩ := deliverData e z rest act bank ok reserve queue pos enough
  have hit : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  obtain ⟨t,path,abi,status,mem,lst⟩ := d.partialReturn e ok.list ok.front hit enough
    (ok.valid.extent _ hit).1 lt
  obtain ⟨snap,front⟩ := ok.remaining e.geometry queue enough lt
  refine ⟨rs,ys,t,path,abi,status,mem,lst.advance e.geometry (by intros;rfl) rfl rfl,
    snap,front,d.checked,d.seen,?_⟩
  intro weight
  have left := d.costBound (Sum.elim List.length weight)
  have right := retainLength (os := os) a.b x n
  exact Nat.le_trans (costSuffix _ _ _ left right) (by unfold n;omega)

end Quic.StreamTell.ARM64
