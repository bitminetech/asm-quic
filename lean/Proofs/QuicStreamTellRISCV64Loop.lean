import Proofs.QuicStreamTellRISCV64LoopExit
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

theorem exitPartial (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (enough : 40 ≤ room q state) (lt : selectedSize q state x < x.data.length) :
    LoopResult l a inner rest initial m start q state tx top s := by
  obtain ⟨rs,ys,t,path,abi,status,out,lst,snap,front,checked,seen,costBound⟩ :=
    runPartial e z rest act bank ok reserve queue pos enough lt
  have hit : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  have effect := ok.keepSuffix e.geometry enough (ok.valid.extent _ hit).1 hit lt
  refine ⟨_,t,remainder a.b m q state x,remaining state x xs (selectedSize q state x),top,false,
    path,.split queue pos enough rfl lt effect,?_,?_,by simp,
    fun _ => ⟨abi,status,out,lst,snap,front⟩⟩
  · rw [queue,List.map_cons,schedule,if_neg (show ¬ x.mask.offset ≠ state.mask.credit.stream.consumed.toNat
      from fun ne => ne pos),roomMask,if_neg (Nat.not_lt.mpr enough),maskSelected,maskedLength,if_pos lt,
      maskRemaining]
    exact ⟨⟨rs,ys,checked,seen,partialLogSame (x := x) (y := x.mask) rfl rfl rfl
      (maskedLength x).symm _ _ rs ys⟩,rfl,rfl,rfl⟩
  · intro weight
    rw [queue,allowanceCons]
    exact Nat.le_trans (costBound weight) (by omega)

theorem exitFull (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (queue : state.queue = x::xs) (pos : x.offset = state.credit.stream.consumed.toNat)
    (enough : 40 ≤ room q state) (full : selectedSize q state x = x.data.length)
    (tail : ∀ {u : RAMMachine} {m' : Bytes},
      Active l a u receivePC → Installed .linuxRV a.b m' (bytes a u) (staged a) →
      LoopReady a.b initial m' start q (received state x xs (selectedSize q state x)) tx
        (advance a.b.extent top x.block) →
      LoopResult l a inner rest initial m' start q (received state x xs (selectedSize q state x))
        tx (advance a.b.extent top x.block) u) :
    LoopResult l a inner rest initial m start q state tx top s := by
  obtain ⟨rs,ys,zs,u,heap,run,loop,stored,next,live,_,seen,bound⟩ :=
    runIteration e z rest act bank ok reserve queue pos enough full
  obtain ⟨log,t,dst,out,post,more,last⟩ := tail loop stored next
  have hit : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  have effect := ok.dropHead e.geometry enough (ok.valid.extent _ hit).1 xs
  refine ⟨_,t,dst,out,post,more,run.append last.route,
    .release queue pos enough rfl full effect heap live (freedView a.b heap x.block) last.changes,
    ?_,?_,last.continueAt,last.stopAt⟩
  · rw [queue,List.map_cons,schedule,if_neg (show ¬ x.mask.offset ≠ state.mask.credit.stream.consumed.toNat
      from fun ne => ne pos),roomMask,if_neg (Nat.not_lt.mpr enough),maskSelected,maskedLength,
      if_neg (Nat.not_lt.mpr (Nat.le_of_eq full.symm))]
    refine ⟨rs,ys,zs,log,?_,?_,?_⟩
    · exact seen
    · have eq := fullLogMask a inner rest x state.count (room q state) rs ys zs
      rw [eq];rfl
    · rw [← maskReceived]
      exact last.trace
  · intro weight
    have after : cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))))) log ≤ allowance xs := last.bound weight
    rw [queue,allowanceCons]
    erw [costAppend]
    exact Nat.add_le_add (bound weight) after

theorem runReceive (e : Loaded l a) (z : ReceiveImages a inner) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (queue : state.queue = xs) :
    LoopResult l a inner rest initial m start q state tx top s := by
  induction xs generalizing s state m top with
  | nil => exact runEmpty e act bank ok queue
  | cons x xs ih =>
    by_cases pos : x.offset = state.credit.stream.consumed.toNat
    · by_cases enough : 40 ≤ room q state
      · by_cases lt : selectedSize q state x < x.data.length
        · exact exitPartial e z rest act bank ok reserve queue pos enough lt
        have hit : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
        have fit := (selectedBounds enough (ok.valid.extent _ hit).1).2
        exact exitFull e z rest act bank ok reserve queue pos enough (by omega)
          (fun next installed ready => ih next installed ready rfl)
      · exact exitShort e z rest act bank ok reserve queue pos (by omega)
    · exact runGap e act bank ok queue pos

end Quic.StreamTell.RISCV64
