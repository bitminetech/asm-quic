import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.StreamDropRx.RISCV64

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
    NoEntry p.entry (Quic.HeapFree.RISCV64.loopTrace p start blocks lists fuel offset order) := by

  have stop : NoEntry p.entry (Quic.HeapFree.RISCV64.stopProbe p) := by
    simp [NoEntry, Quic.HeapFree.RISCV64.stopProbe, Quic.HeapFree.RISCV64.plain, Quic.HeapFree.RISCV64.address, Quic.HeapFree.RISCV64.plain, Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.returnTrace]
  have basic (buddy : Nat) : NoEntry p.entry (Quic.HeapFree.RISCV64.basicProbe p start buddy) := by
    simp [NoEntry, Quic.HeapFree.RISCV64.basicProbe, Quic.HeapFree.RISCV64.plain,
      Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.address, Quic.HeapFree.RISCV64.plain, Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.returnTrace]
  have probe (buddy : Nat) : NoEntry p.entry (Quic.HeapFree.RISCV64.orderProbe p start buddy) := by
    simp [NoEntry, Quic.HeapFree.RISCV64.orderProbe, Quic.HeapFree.RISCV64.plain,
      Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.address, Quic.HeapFree.RISCV64.plain, Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.returnTrace]
  have merge (k buddy : Nat) (pair : Option Nat × Option Nat) :
      NoEntry p.entry (Quic.HeapFree.RISCV64.mergeTrace p start k buddy pair) := by
    rcases pair with ⟨prev, next⟩
    by_cases h : k ≤ buddyOffset k buddy <;> cases prev <;> cases next <;> simp [NoEntry, h, Quic.HeapFree.RISCV64.mergeTrace,
      Quic.HeapFree.RISCV64.linkTrace, Quic.HeapFree.RISCV64.prevTrace, Quic.HeapFree.RISCV64.nextTrace,
      Quic.HeapFree.RISCV64.mergeTail, Quic.HeapFree.RISCV64.plain, Quic.HeapFree.RISCV64.writeEvent,
      Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.address, Quic.HeapFree.RISCV64.plain, Quic.HeapFree.RISCV64.readEvent, Quic.HeapFree.RISCV64.returnTrace]
  induction fuel generalizing offset order with
  | zero => exact stop
  | succ k ih =>
    simp only [Quic.HeapFree.RISCV64.loopTrace]
    split
    · apply ((stop.append (basic _)).append (probe _)).append
      split
      · exact (merge _ _ _).append (ih _ _)
      · simp [NoEntry]
    · exact stop.append (basic _)


open Quic.HeapFree.RISCV64

theorem callee_trace_away {m : Bytes} {n : Nat} (p : Buffers) (h : Heap m n) (b : Block) :
    NoEntry p.entry (releaseTrace p h b).tail := by
  have scan (k : Nat) : NoEntry p.entry (scanTrace p k) := by
    induction k with
    | zero => simp [scanTrace,NoEntry,plain,address]
    | succ k ih =>
      rw [scanTrace]
      exact NoEntry.append (by simp [NoEntry,plain,address]) ih
  have entryTail : NoEntry p.entry (entryTrace p h.start b.offset h.top).tail :=
    (((show NoEntry p.entry (offsetTrace p).tail by simp [NoEntry,offsetTrace,plain,address]).append
      (show NoEntry p.entry (geometryTrace p) by simp [NoEntry,geometryTrace,readEvent,plain,address])).append
      (scan _)).append (show NoEntry p.entry (usedTrace p (h.start+b.offset)) by
        simp [NoEntry,usedTrace,plain,readEvent,writeEvent,address])
  have push (d k : Nat) (head : Option Nat) :
      NoEntry p.entry (pushTrace p h.start d k head) := by
    cases head <;> simp [NoEntry,pushTrace,pushHeaders,pushLinks,pushTail,plain,
      writeEvent,address,readEvent,returnTrace]
  exact (entryTail.append (loop_away p h.start h.blocks h.freeList _ _ _)).append (push _ _ _)

theorem callee_trace_head {m : Bytes} {n : Nat} (p : Buffers) (h : Heap m n) (b : Block) :
    releaseTrace p h b = readEvent p 0 p.offset 8 :: (releaseTrace p h b).tail := rfl

end Quic.StreamDropRx.RISCV64
