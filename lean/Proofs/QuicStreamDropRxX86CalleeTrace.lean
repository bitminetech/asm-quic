import Proofs.QuicHeapFreeX86

namespace Quic.StreamDropRx.X86_64

open Quic.Baseline
open Quic.HeapAlloc (Heap Bytes Block)
open Quic.HeapFree
open Quic.HeapFree.Registered

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

private abbrev NoEntry (base : Address) (es : List Event) : Prop :=
  ∀ e ∈ es, e.pc ≠ base

private theorem NoEntry.append {base : Address} {xs ys : List Event}
    (x : NoEntry base xs) (y : NoEntry base ys) : NoEntry base (xs ++ ys) :=
  fun e mem => (List.mem_append.mp mem).elim (x e) (y e)

private theorem loop_away (p : Buffers) (start : Nat) (blocks : List Block) (lists : Nat → List Nat)
    (fuel offset order : Nat) :
    NoEntry p.entry (Quic.HeapFree.X86_64.loopTrace p start blocks lists fuel offset order) := by

  have stop : NoEntry p.entry (Quic.HeapFree.X86_64.stopProbe p) := by
    simp [NoEntry, Quic.HeapFree.X86_64.stopProbe, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.addr, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.returnTrace]
  have basic (buddy : Nat) : NoEntry p.entry (Quic.HeapFree.X86_64.basicProbe p start buddy) := by
    simp [NoEntry, Quic.HeapFree.X86_64.basicProbe, Quic.HeapFree.X86_64.plain,
      Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.addr, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.returnTrace]
  have probe (buddy : Nat) : NoEntry p.entry (Quic.HeapFree.X86_64.orderProbe p start buddy) := by
    simp [NoEntry, Quic.HeapFree.X86_64.orderProbe, Quic.HeapFree.X86_64.plain,
      Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.addr, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.returnTrace]
  have merge (k buddy : Nat) (pair : Option Nat × Option Nat) :
      NoEntry p.entry (Quic.HeapFree.X86_64.mergeTrace p start k buddy pair) := by
    rcases pair with ⟨prev, next⟩
    cases prev <;> cases next <;> simp [NoEntry, Quic.HeapFree.X86_64.mergeTrace,
      Quic.HeapFree.X86_64.linkReads, Quic.HeapFree.X86_64.prevTrace, Quic.HeapFree.X86_64.nextTrace,
      Quic.HeapFree.X86_64.backedgeTrace, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.writeEvent,
      Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.addr, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.returnTrace]
  induction fuel generalizing offset order with
  | zero => exact stop
  | succ k ih =>
    simp only [Quic.HeapFree.X86_64.loopTrace]
    split
    · apply ((stop.append (basic _)).append (probe _)).append
      split
      · exact (merge _ _ _).append (ih _ _)
      · simp [NoEntry]
    · exact stop.append (basic _)

theorem callee_trace_away {m : Bytes} {n : Nat} (p : Buffers) (h : Heap m n) (b : Block) :
    NoEntry p.entry (Quic.HeapFree.X86_64.releaseTrace p h b).tail := by
  have entryTail : NoEntry p.entry (Quic.HeapFree.X86_64.entryTrace p h.start b.offset).tail := by
    simp [NoEntry, Quic.HeapFree.X86_64.entryTrace, Quic.HeapFree.X86_64.addr, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.returnTrace]
  have push (d k : Nat) (head : Option Nat) :
      NoEntry p.entry (Quic.HeapFree.X86_64.pushTrace p h.start d k head) := by
    cases head <;> simp [NoEntry, Quic.HeapFree.X86_64.pushTrace, Quic.HeapFree.X86_64.headerTrace,
      Quic.HeapFree.X86_64.linkTrace, Quic.HeapFree.X86_64.tailTrace, Quic.HeapFree.X86_64.plain,
      Quic.HeapFree.X86_64.writeEvent, Quic.HeapFree.X86_64.addr, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.readEvent, Quic.HeapFree.X86_64.returnTrace]
  exact (entryTail.append (loop_away p h.start h.blocks h.freeList _ _ _)).append (push _ _ _)

theorem callee_trace_head {m : Bytes} {n : Nat} (p : Buffers) (h : Heap m n) (b : Block) :
    Quic.HeapFree.X86_64.releaseTrace p h b =
      ⟨p.entry, 3, [(.read, p.offset, 8)]⟩ :: (Quic.HeapFree.X86_64.releaseTrace p h b).tail := by
  unfold Quic.HeapFree.X86_64.releaseTrace Quic.HeapFree.X86_64.entryTrace
  simp [Quic.HeapFree.X86_64.addr]

end Quic.StreamDropRx.X86_64
