import Proofs.QuicStreamDropRxARM64Calls
import Proofs.QuicHeapFreeARM64

namespace Quic.StreamDropRx.ARM64

open Quic.Baseline
open Quic.HeapAlloc (Heap Bytes Block)
open Quic.HeapFree
open Quic.HeapFree.Registered

private abbrev NoEntry (base : Address) (es : List Event) : Prop :=
  ∀ e ∈ es, e.pc ≠ base

private theorem NoEntry.append {base : Address} {xs ys : List Event}
    (x : NoEntry base xs) (y : NoEntry base ys) : NoEntry base (xs ++ ys) :=
  fun e mem => (List.mem_append.mp mem).elim (x e) (y e)

private theorem loop_away (p : Buffers) (start : Nat) (blocks : List Block) (lists : Nat → List Nat)
    (fuel offset order : Nat) :
    NoEntry p.entry (Quic.HeapFree.ARM64.loopTrace p start blocks lists fuel offset order) := by
  have stop : NoEntry p.entry (Quic.HeapFree.ARM64.stopProbe p) := by
    simp [NoEntry, Quic.HeapFree.ARM64.stopProbe, Quic.HeapFree.ARM64.plain, Quic.HeapFree.ARM64.pcAt]
  have basic (buddy : Nat) : NoEntry p.entry (Quic.HeapFree.ARM64.basicProbe p start buddy) := by
    exact stop.append (by
      simp [NoEntry, Quic.HeapFree.ARM64.plain, Quic.HeapFree.ARM64.pcAt])
  have probe (buddy : Nat) : NoEntry p.entry (Quic.HeapFree.ARM64.orderProbe p start buddy) := by
    simp [NoEntry, Quic.HeapFree.ARM64.orderProbe, Quic.HeapFree.ARM64.plain, Quic.HeapFree.ARM64.pcAt]
  have merge (k buddy : Nat) (pair : Option Nat × Option Nat) :
      NoEntry p.entry (Quic.HeapFree.ARM64.mergeEvents p start k buddy pair) := by
    rcases pair with ⟨prev, next⟩
    cases prev <;> cases next <;> simp [NoEntry, Quic.HeapFree.ARM64.mergeEvents,
      Quic.HeapFree.ARM64.linkReads, Quic.HeapFree.ARM64.prevTrace, Quic.HeapFree.ARM64.nextTrace,
      Quic.HeapFree.ARM64.plain, Quic.HeapFree.ARM64.writeEvent, Quic.HeapFree.ARM64.pcAt]
  induction fuel generalizing offset order with
  | zero => exact stop
  | succ k ih =>
    simp only [Quic.HeapFree.ARM64.loopTrace]
    split
    · apply (basic _).append
      apply (probe _).append
      split
      · exact (merge _ _ _).append (ih _ _)
      · simp [NoEntry]
    · exact basic _

theorem callee_trace_away {m : Bytes} {n : Nat} (p : Buffers) (h : Heap m n) (b : Block) :
    NoEntry p.entry (Quic.HeapFree.ARM64.releaseTrace p h b).tail := by
  have entryTail : NoEntry p.entry (Quic.HeapFree.ARM64.entryTrace p h.start b.offset).tail := by
    simp [NoEntry, Quic.HeapFree.ARM64.entryTrace, Quic.HeapFree.ARM64.pcAt]
  have push (d k : Nat) (head : Option Nat) :
      NoEntry p.entry (Quic.HeapFree.ARM64.pushTrace p h.start d k head) := by
    cases head <;> simp [NoEntry, Quic.HeapFree.ARM64.pushTrace, Quic.HeapFree.ARM64.headerTrace,
      Quic.HeapFree.ARM64.pushLinkTrace, Quic.HeapFree.ARM64.pushTailTrace, Quic.HeapFree.ARM64.plain,
      Quic.HeapFree.ARM64.writeEvent, Quic.HeapFree.ARM64.pcAt]
  exact (entryTail.append (loop_away p h.start h.blocks h.freeList _ _ _)).append (push _ _ _)

theorem callee_trace_head {m : Bytes} {n : Nat} (p : Buffers) (h : Heap m n) (b : Block) :
    Quic.HeapFree.ARM64.releaseTrace p h b =
      ⟨p.entry, 4, [(.read, p.offset, 8)]⟩ :: (Quic.HeapFree.ARM64.releaseTrace p h b).tail := by
  unfold Quic.HeapFree.ARM64.releaseTrace Quic.HeapFree.ARM64.entryTrace
  simp only [List.cons_append, List.tail_cons, Quic.HeapFree.ARM64.pcAt, Nat.mul_zero,
    BitVec.add_zero]

end Quic.StreamDropRx.ARM64
