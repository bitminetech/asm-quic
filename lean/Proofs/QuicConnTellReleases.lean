import Proofs.QuicConnTellEdits
import Proofs.QuicStreamFreeDirectory

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)
open Quic.StreamFree (Field Directory)
open Quic.StreamDropRx (heapAfterRelease viewHeap)

set_option maxHeartbeats 3000000

structure Window (l : StreamFree.Layout) (start : Nat) : Prop where
  low : fixedBytes ≤ l.conn
  middle : l.conn+2520 ≤ l.table
  table : l.table ≤ l.stream
  high : l.stream+352 ≤ start

def SlotEdit (l : StreamFree.Layout) (i : Nat) := l.stream+32 ≤ i ∧ i < l.stream+352

def FlowEdit (l : StreamFree.Layout) (i : Nat) :=
  SlotEdit l i ∨ (l.conn+72 ≤ i ∧ i < l.conn+80) ∨
    (l.conn+2128 ≤ i ∧ i < l.conn+2184)

def RetireEdit (l : StreamFree.Layout) (i : Nat) :=
  (l.stream ≤ i ∧ i < l.stream+352) ∨ ∃ d, Field l d ∧ d ≤ i ∧ i < d+8

variable {m t u : Bytes} {n off start : Nat} {l : StreamFree.Layout}
    {h : Heap m n} {k : Heap t n} {edit keep : Nat → Prop}
    {rs : List Nat} {ws : List Write}

theorem connBounds (b : StreamFree.Bounds l start) :
    fixedBytes ≤ l.conn ∧ l.conn+2520 ≤ l.table := by
  have := b.ownerBound
  unfold fixedBytes StreamFree.Layout.conn StreamFree.Layout.table
    ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride StreamAt.tableOffset
  omega

theorem Window.ofDirectory (d : Directory l m h.start) : Window l h.start := by
  have c := connBounds d.bounds
  refine ⟨c.1,c.2,?_,(d.slot (heap := h)).beforeHeap⟩
  unfold StreamFree.Layout.stream StreamFree.Layout.slot StreamAt.slotOffset
  omega

theorem Window.move (w : Window l h.start) (e : Transit h k edit keep rs) : Window l k.start :=
  e.start.symm ▸ w

theorem detachTransit (w : Window l h.start) (v : Write)
    (lo : l.stream ≤ v.offset) (hi : v.offset+v.width ≤ l.stream+352)
    (given : Heap (v.apply m) n) : Transit h given (RetireEdit l) keep [] := by
  have changed := (Edits.refl h (RetireEdit l) keep).write v (by
    intro i a b
    exact .inl ⟨Nat.le_trans w.low (by have := w.middle;have := w.table;omega),
      Nat.lt_of_lt_of_le b (Nat.le_trans hi w.high),.inl ⟨by omega,by omega⟩⟩)
  exact changed.transit.thenStep (Transit.view _ given (fun _ _ => rfl))

theorem sendTransit (run : StreamDrop.Releases n l.stream m rs ws t)
    (w : Window l h.start) (away : ∀ addr ∈ rs, ¬ keep addr) :
    ∃ k : Heap t n, Transit h k (RetireEdit l) keep rs := by
  induction run with
  | empty => exact ⟨_,.refl h⟩
  | @cons m off rest _ _ given live tail ih =>
    obtain ⟨a,pick⟩ := live
    have one := detachTransit (keep := keep) w (StreamDrop.detach l.stream rest)
      (by change l.stream ≤ l.stream+72;omega)
      (by change l.stream+72+8 ≤ l.stream+352;omega) given
    have two := one.thenStep (Transit.release pick (away _ List.mem_cons_self))
    obtain ⟨k,next⟩ := ih (h := heapAfterRelease given pick) (w.move two)
      (fun addr mem => away addr (.tail _ mem))
    exact ⟨k,two.thenStep next⟩

theorem receiveTransit (run : StreamDropRx.Releases n l.stream m rs ws t)
    (w : Window l h.start) (away : ∀ addr ∈ rs, ¬ keep addr) :
    ∃ k : Heap t n, Transit h k (RetireEdit l) keep rs := by
  induction run with
  | empty => exact ⟨_,.refl h⟩
  | @cons m off rest _ _ given live tail ih =>
    obtain ⟨a,pick⟩ := live
    have one := detachTransit (keep := keep) w (StreamDropRx.detach l.stream rest)
      (by change l.stream ≤ l.stream+304;omega)
      (by change l.stream+304+8 ≤ l.stream+352;omega) given
    have two := one.thenStep (Transit.release pick (away _ List.mem_cons_self))
    obtain ⟨k,next⟩ := ih (h := heapAfterRelease given pick) (w.move two)
      (fun addr mem => away addr (.tail _ mem))
    exact ⟨k,two.thenStep next⟩

theorem finishTransit (d : Directory l m h.start) (w : Window l k.start)
    (same : k.start = h.start) :
    ∃ y : Heap (StreamFree.finish l t) n, Transit k y (RetireEdit l) keep [] := by
  have loc := d.bypass_field
  have fit := Field.fit d.bounds loc
  have first := (Edits.refl k (RetireEdit l) keep).write (StreamFree.bypass l) (by
    intro i a b
    refine .inl ⟨by omega,?_,.inr ⟨_,loc,a,b⟩⟩
    change i < (StreamFree.bypass l).offset+8 at b
    omega)
  have last := first.write (StreamFree.clear l) (by
    intro i a b
    change l.stream+4 ≤ i at a
    change i < l.stream+4+4 at b
    have := w.low
    have := w.middle
    have := w.table
    have := w.high
    exact .inl ⟨by omega,by omega,.inl ⟨by omega,by omega⟩⟩)
  exact ⟨last.heap,last.transit⟩

theorem retiredTransit {tx rx : List Nat} (d : Directory l m h.start)
    (result : StreamFree.Result l n m tx rx t)
    (away : ∀ addr ∈ tx ++ rx, ¬ keep addr) :
    ∃ k : Heap t n, Transit h k (RetireEdit l) keep (tx ++ rx) := by
  obtain ⟨_,_,_,_,send,receive,_,rfl⟩ := result
  have w := Window.ofDirectory (h := h) d
  obtain ⟨_,one⟩ := sendTransit (h := h) (keep := keep) send w
    (fun addr mem => away addr (List.mem_append_left _ mem))
  obtain ⟨_,two⟩ := receiveTransit (keep := keep) receive (w.move one)
    (fun addr mem => away addr (List.mem_append_right _ mem))
  have both := one.thenStep two
  obtain ⟨y,last⟩ := finishTransit (h := h) (keep := keep) d (w.move both) both.start
  exact ⟨y,by simpa only [List.append_nil] using both.thenStep last⟩

end Quic.ConnTell.Registered
