import Proofs.QuicStreamTellRISCV64DataCost
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellLoopReady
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

structure ReceiveImages (a : Invocation) (inner : Load .linuxRV) : Prop where
  notice : NoticeImages a inner
  copy : CopyImage a
  heap : HeapImage a

theorem deliverData (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (enough : 40 ≤ room q state) :
    ∃ rs ys t, Delivered l a inner (heapChildren a rest) initial m start q state x rs ys s t := by
  obtain ⟨rs,ys,t,h⟩ := runData e z.notice (copyChildren a (heapChildren a rest)) act ok.front queue pos
    ok.list.source ok.list.aligned reserve bank (ok.handles e.geometry) enough
  have hit : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  obtain ⟨w,d⟩ := h.deliver e z.copy ok.list ok.front hit (ok.fields.connWord e.geometry)
    enough (ok.valid.extent _ hit).1
  exact ⟨rs,ys,w,d⟩

def fullLog (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (x : Segment) (count r : Nat) (rs : RoomLog) (ys : StreamLog) (zs : HeapLog) :=
  deliveredLog a inner (heapChildren a rest) x count r rs ys ++ releaseLog a inner rest x zs

structure FullSeen (a : Invocation) (inner : Load .linuxRV) (top : Shape) (off count n : Nat)
    (rs : RoomLog) (ys : StreamLog) (zs : HeapLog) : Prop where
  checked : CheckedRoom a .data rs
  seen : DataSeen a inner count n ys
  released : HeapSeen (Quic.HeapFree.RISCV64.registered) (publicHeap .linuxRV a.b a.calls top off) zs

theorem runIteration (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (enough : 40 ≤ room q state) (full : selectedSize q state x = x.data.length) :
    ∃ rs ys zs t, ∃ (heap : Heap (localBytes a.b (detached a.b m q state x xs)) a.b.extent),
      Route engine .linuxRV a.b (receiveChildren a inner rest)
        (fullLog a inner rest x state.count (room q state) rs ys zs) s t ∧
      Active l a t receivePC ∧
      Installed .linuxRV a.b (freedMemory a.b heap x.block) (bytes a t) (staged a) ∧
      LoopReady a.b initial (freedMemory a.b heap x.block) start q
        (received state x xs (selectedSize q state x)) tx (advance a.b.extent top x.block) ∧
      (∃ c, allocatedBlock heap x.block = some c) ∧ shape heap = top ∧
      FullSeen a inner top x.block state.count x.data.length rs ys zs ∧
      ∀ weight : rest.Log → Nat, cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))))))
        (fullLog a inner rest x state.count (room q state) rs ys zs) ≤ 2590+8*x.data.length := by
  obtain ⟨rs,ys,u,d⟩ := deliverData e z rest act bank ok reserve queue pos enough
  obtain ⟨link,heap,c,pick,eq,next⟩ := ok.detach e.geometry queue pos enough full
  have hit : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  obtain ⟨zs,t,path,loop,after,_,seen,bound⟩ := d.fullBlock e z.heap ok.list
    (ok.front.span _ hit) enough (ok.valid.extent _ hit).1 full link heap pick
  refine ⟨rs,ys,zs,t,heap,path,loop,after,next,⟨c,pick⟩,eq,
    ⟨d.checked,by rw [← full];exact d.seen,by rw [← eq];exact seen⟩,?_⟩
  intro weight
  have left := d.costBound (Sum.elim List.length weight)
  have right := releaseCost a inner rest x zs weight bound
  unfold fullLog
  erw [costAppend]
  exact Nat.le_trans (Nat.add_le_add left right) (by omega)

variable {zs : HeapLog} {other : Invocation} {y : Segment}
    {rs' : RoomLog} {ys' : StreamLog} {zs' : HeapLog}

theorem FullSeen.pair (one : FullSeen a inner top x.block count x.data.length rs ys zs)
    (two : FullSeen other inner top y.block count y.data.length rs' ys' zs')
    (same : a.b = other.b) (links : a.calls = other.calls)
    (blk : x.block = y.block) (len : x.data.length = y.data.length) (r : Nat) :
    fullLog a inner rest x count r rs ys zs = fullLog other inner rest y count r rs' ys' zs' := by
  have er := one.checked.same two.checked same links
  have right := two.seen
  rw [← len] at right
  have ey := one.seen.same right same links
  have seen := two.released
  rw [← same,← links,← blk] at seen
  have ez := one.released.same seen heapVerified
  subst rs' ys' zs'
  unfold fullLog
  rw [deliveredLogSame count r rs ys same links blk len,releaseLogSame zs same blk]
  rfl

end Quic.StreamTell.RISCV64
