import Expected.QuicDiscardSpaceOutcome
import Proofs.QuicDiscardSpaceRelease

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc Quic.HeapFree
open Quic.DropSpaceRecords (Request decode writeWord writeWord_outside WordContains)
set_option maxHeartbeats 460000
set_option maxRecDepth 16000
variable {m arg out : Bytes} {n : Nat} {q : Request}

/-- The next allocator call needs the order of the free lists as well
    as the set of payloads that remain allocated. -/
def Evolution (before : Topology) (m : Bytes) (q : Request) (final : Topology) : Prop :=
  (discarded m q = true ∧ final = before) ∨
  (discarded m q = false ∧ ∃ mid, Transition before (send m q) mid ∧
    Transition mid (receive m q) final)

def Partition (a : Loan m n q) (out : Bytes) : Prop :=
  ∃ next : Heap out n, next.start = a.heap.start ∧ next.top = a.heap.top ∧
    Evolution (topology a.heap) m q (topology next) ∧
    ∀ off, (∃ b, allocatedBlock next off = some b) ↔
      Retained m q off ∧ (∃ b, allocatedBlock a.heap off = some b)

def Detailed (a : Loan m n q) (arg out : Bytes) : Prop :=
  Result n m arg out ∧ Partition a out

theorem Detailed.outcome {a : Loan m n q} (h : Detailed a arg out) : Outcome a arg out := by
  obtain ⟨ref,next,start,top,_,keep⟩ := h
  exact ⟨ref,next,start,top,keep⟩

theorem partition_already (a : Loan m n q) (done : discarded m q = true) (same : Same n out m) :
    Partition a out := by
  refine ⟨StreamDropRx.viewHeap a.heap same,rfl,rfl,.inl ⟨done,rfl⟩,fun off => ?_⟩
  rw [StreamDropRx.view_allocated]
  exact ⟨fun h => ⟨.inl done,h⟩,And.right⟩

theorem cleanup_frame {before : Bytes} (q : Request) (i : Nat)
    (apart : i < q.connection ∨ q.connection + 2520 ≤ i) :
    rearm (clear before q) q.connection i = before i := by
  have bound := space_end q
  have low : q.connection ≤ space q := Nat.le_add_right _ _
  unfold rearm clear
  dsimp only
  repeat' rw [writeWord_outside _ _ _ _ (by unfold WordContains; omega)]

theorem finish {released : Bytes} (a : Loan m n q)
    (h : Heap released n) (start : h.start = a.heap.start)
    (same : Same n out (rearm (clear released q) q.connection)) :
    ∃ final : Heap out n, final.start = h.start ∧ final.top = h.top ∧ topology final = topology h ∧
      ∀ p, allocatedBlock final p = allocatedBlock h p := by
  have keep : ∀ i, Metadata h i → out i = released i := by
    intro i hi
    rw [same i (metadata_in h hi)]
    apply cleanup_frame
    have bounds := a.toNode.range
    rcases hi with hi | ⟨b,_,lo,_⟩ <;> omega
  exact ⟨carry h keep,rfl,rfl,rfl,fun _ => rfl⟩

theorem outcome_already (a : Loan m n (decode arg))
    (done : discarded m (decode arg) = true) (same : Same n out m) :
    Outcome a arg out := by
  refine ⟨.already done same,StreamDropRx.viewHeap a.heap same,rfl,rfl,fun off => ?_⟩
  rw [StreamDropRx.view_allocated]
  exact ⟨fun h => ⟨.inl done,h⟩,And.right⟩

private theorem same_self (n : Nat) (state : Bytes) : Same n state state := fun _ _ => rfl

/-- The release grants used below are constructed from the initialized heap
    and the checked state changes, without a second allocator assumption. -/
theorem reference_total (a : Loan m n (decode arg)) : ∃ result, Outcome a arg result := by
  let q : Request := decode arg
  cases live : discarded m (decode arg) with
  | true => exact ⟨m,outcome_already a live (same_self n _)⟩
  | false =>
    let marked := mark m (decode arg)
    let retired := (DropSpaceRecords.run (mark m (decode arg)) arg).1
    obtain ⟨h,start,top,_,preserved,tx,rx,_,readRx⟩ :=
      retired_heap a live (arg := arg) rfl (same_self n (DropSpaceRecords.run (mark m (decode arg)) arg).1)
    let sent := after h (send m q)
    obtain ⟨_,h1,start1,top1,_,grant1,kept1⟩ :=
      second_grant a live h start tx rx readRx (out := sent) (same_self n _)
    let released := after h1 (receive m q)
    obtain ⟨h2,start2,top2,_,kept2⟩ := release_heap h1 grant1 (out := released) (same_self n _)
    let cleared := clear released q
    let final := rearm cleared q.connection
    obtain ⟨h3,start3,top3,_,kept3⟩ := finish a h2 (start2.trans (start1.trans start))
      (out := final) (same_self n _)
    refine ⟨final,?_,h3,start3.trans (start2.trans (start1.trans start)),
      top3.trans (top2.trans (top1.trans top)),fun off => ?_⟩
    · exact .discard (marked := marked) (retired := retired) (sent := sent)
        (released := released) (cleared := cleared) live (same_self n _) (same_self n _)
        ⟨h,tx,same_self n _⟩ ⟨h1,grant1,same_self n _⟩ (same_self n _) (same_self n _)
    · rw [kept3,kept2,kept1,preserved]
      unfold Retained
      simp only [live,Bool.false_eq_true,false_or]
      exact ⟨fun ⟨r,s,b⟩ => ⟨⟨s,r⟩,b⟩,fun ⟨⟨s,r⟩,b⟩ => ⟨r,s,b⟩⟩

end Quic.DiscardSpace.Registered
