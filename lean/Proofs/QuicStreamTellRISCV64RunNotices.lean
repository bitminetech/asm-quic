import Proofs.QuicStreamTellRISCV64TraceNotices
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

private theorem checkBound {α : Type} (w : α → Nat) {es : List Event}
    {xs : List (Observation α)} {n k : Nat} (h : es.length ≤ 10)
    (small : cost w xs ≤ k) (le : 10+k ≤ 112*(n+1)) :
    cost w (es.map Observation.step ++ xs) ≤ 112*(n+1) := by
  rw [costAppend,costSteps]
  exact Nat.le_trans (Nat.add_le_add h small) le

private theorem noticeBound {α : Type} (w : α → Nat) {es : List Event}
    {xs ys : List (Observation α)} {n : Nat} (h : es.length ≤ 10)
    (small : cost w xs ≤ 102) (tail : cost w ys ≤ 112*n) :
    cost w (es.map Observation.step ++ (xs ++ ys)) ≤ 112*(n+1) := by
  apply checkBound w (k := 102 + 112*n) h _ (by omega)
  rw [costAppend]
  exact Nat.add_le_add small tail

structure NoticeExit (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State)
    (tx : List Nat) (top : Shape) (fs : List Late) (s : RAMMachine) (log : NoticeLog rest.Log) (t : RAMMachine)
    (dst : Bytes) (out : Quic.StreamTell.State) (more : Bool) : Prop where
  route : Route engine .linuxRV a.b (noticeChildren a inner rest) log s t
  changes : NoticeChanges a.b.layout a.b.extent q fs (localBytes a.b m) state (localBytes a.b dst) out more
  trace : traceNotices a inner rest q.mask fs state.mask log out.mask more
  bound : ∀ weight : rest.Log → Nat, cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))) log ≤ 112*fs.length
  ready : LoopReady a.b initial dst start q out tx top
  continueAt : more = true → Active l a t (afterLate .ack) ∧
    Installed .linuxRV a.b dst (bytes a t) (staged a)
  stopAt : more = false → restores a t ∧ HasWord t 10 0 ∧ Unchanged .linuxRV a.b dst (bytes a t)

theorem runNotices (e : Loaded l a) (z : NoticeImages a inner) (rest : Children RAMMachine)
    (fs : List Late) (order : checksInOrder fs)
    (act : Active l a s (nextCheck fs))
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve) :
    ∃ log t dst out more, NoticeExit (l := l) a inner rest initial m start q state tx top fs s log t dst out more := by
  induction fs generalizing state m s with
  | nil =>
    refine ⟨[],s,m,state,true,.block (.nil s) Scoped.empty,.done,?_,?_,ok,fun _ => ⟨act,bank⟩,by simp⟩
    · rw [traceNotices]
      exact ⟨rfl,rfl,rfl⟩
    · intro weight;exact Nat.le_refl 0
  | cons f fs ih =>
    rw [checksInOrder] at order
    obtain ⟨u,path,scope,next,stored⟩ := checkLate e f act bank ok.fields
    have first := Route.block (c := noticeChildren a inner rest) path scope
    have short := noticeGuardLength a.b (flags state) f
    by_cases absent : f.bypass q state = true
    · rw [if_pos absent,order.1] at next
      obtain ⟨log,t,dst,out,more,h⟩ := ih order.2 next stored ok
      refine ⟨_,t,dst,out,more,first.append h.route,.skip absent h.changes,?_,?_,h.ready,h.continueAt,h.stopAt⟩
      · rw [traceNotices,Late.bypassMask,if_pos absent]
        exact ⟨log,rfl,h.trace⟩
      · intro weight
        exact checkBound _ (n := fs.length) short (h.bound weight) (by omega)
    rw [if_neg absent] at next
    by_cases small : room q state < f.size
    · obtain ⟨rs,t,last,abi,status,frame,seen⟩ := runLateShort e z rest f next stored ok reserve small
      refine ⟨_,t,m,state,false,first.append last,.short absent small,?_,?_,ok,by simp,
        fun _ => ⟨abi,status,frame⟩⟩
      · rw [traceNotices,Late.bypassMask,if_neg absent,roomMask,if_pos small]
        exact ⟨⟨rs,seen,rfl⟩,rfl,rfl⟩
      · intro weight
        exact checkBound _ (n := fs.length) short (lateShortBound (f := f) seen inner rest weight) (by omega)
    have fits := Nat.le_of_not_lt small
    obtain ⟨rs,ys,v,mid,atNext,posted,ready,seen⟩ := runLate e z rest f next stored ok reserve fits
    rw [order.1] at atNext
    obtain ⟨log,t,dst,out,more,h⟩ := ih order.2 atNext posted ready
    refine ⟨_,t,dst,out,more,first.append (mid.append h.route),
      .emit absent fits (Late.effect e.geometry (f.ready ok.list fits)) h.changes,
      ?_,?_,h.ready,h.continueAt,h.stopAt⟩
    · rw [traceNotices,Late.bypassMask,if_neg absent,roomMask,if_neg small]
      have tail := h.trace
      rw [Late.resultMask] at tail
      exact ⟨rs,ys,log,seen,rfl,tail⟩
    · intro weight
      exact noticeBound _ (n := fs.length) short (seen.bound rest weight) (h.bound weight)

end Quic.StreamTell.RISCV64
