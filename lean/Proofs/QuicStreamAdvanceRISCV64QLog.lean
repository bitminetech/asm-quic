import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Rotate
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

open Quic.HeapAlloc (Block)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec after coalesce)
open Quic.StreamDropRx (released releasedList released_mem heapAfterRelease)

structure Topology {m m' : Bytes} {n : Nat} (h : Heap m n) (h' : Heap m' n) : Prop where
  start : h.start = h'.start
  top : h.top = h'.top
  blocks : ∀ b, b ∈ h.blocks ↔ b ∈ h'.blocks
  lists : h.freeList = h'.freeList

theorem Topology.anchor {m m' : Bytes} {n off : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') {b b' : Block}
    (pick : allocatedBlock h off = some b) (pick' : allocatedBlock h' off = some b') : b = b' := by
  obtain ⟨mem, _, ptr⟩ := allocatedBlock_spec pick
  obtain ⟨mem', _, ptr'⟩ := allocatedBlock_spec pick'
  have offEq : b.offset = b'.offset := by
    rw [← same.start] at ptr'
    unfold Quic.HeapFree.payloadOffset at ptr ptr'
    omega
  exact Quic.HeapFree.RISCV64.header_unique h mem ((same.blocks b').mpr mem') offEq

theorem Topology.release {m m' : Bytes} {n off : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') {b : Block}
    (pick : allocatedBlock h off = some b) (pick' : allocatedBlock h' off = some b) :
    Topology (heapAfterRelease h pick) (heapAfterRelease h' pick') := by
  let r := coalesce h (h.top - b.order) b.offset b.order
  let r' := coalesce h' (h'.top - b.order) b.offset b.order
  have runs : r = r' := by
    unfold r r'
    rw [same.top]
    exact Quic.HeapFree.RISCV64.coalesce_topology h h' same.blocks _ _ _
  refine ⟨same.start, same.top, ?_, ?_⟩
  · intro a
    change a ∈ released r b h.blocks ↔ a ∈ released r' b h'.blocks
    rw [← runs, released_mem h.uniqueBlock, released_mem h'.uniqueBlock, same.blocks]
  · change releasedList r h.freeList = releasedList r' h'.freeList
    rw [runs, same.lists]

theorem Topology.releaseTrace {m m' : Bytes} {n : Nat} {h : Heap m n} {h' : Heap m' n}
    (same : Topology h h') (p : Quic.HeapFree.Registered.Buffers) (b : Block) :
    Quic.HeapFree.RISCV64.releaseTrace p h b = Quic.HeapFree.RISCV64.releaseTrace p h' b := by
  unfold Quic.HeapFree.RISCV64.releaseTrace
  simp only [same.start, same.top, same.lists,
    Quic.HeapFree.RISCV64.loop_topology _ _ _ same.blocks, Quic.HeapFree.RISCV64.coalesce_topology h h' same.blocks]

def releaseEvents (p : Buffers) (k off : Nat) (rest : List Nat)
    {m : Bytes} {n : Nat} (h : Heap m n) (b : Block) : List Event :=
  probeTrace p k off ++ (unlinkTrace p k off rest.isEmpty ++ (loanTrace p k ++
    (Quic.HeapFree.RISCV64.releaseTrace (traceBuffers p) h b ++ rotateTrace p k)))

def stoppedTrace (p : Buffers) (k : Nat) : List Nat → List Event
  | [] => inspectTrace p k
  | off :: _ => probeTrace p k off

inductive QueueLog (p : Buffers) (k : Nat) :
    {m : Bytes} → Heap m p.extent → List Nat → List Nat → List Event → Prop
  | stop {m : Bytes} {h : Heap m p.extent} {q} : QueueLog p k h q [] (stoppedTrace p k q)
  | step {m : Bytes} {h : Heap m p.extent} {off rest released tail} {b : Block}
      (a : Queue h k (off::rest))
      (pick : allocatedBlock ((unlink_edit k off m rest).heap h a.slot) off = some b)
      (more : QueueLog p k (heapAfterRelease _ pick) rest released tail) :
      QueueLog p k h (off::rest) (off::released)
        (releaseEvents p k off rest ((unlink_edit k off m rest).heap h a.slot) b ++ tail)

theorem QueueLog.unique {k : Nat} {m u : Bytes} {h : Heap m p.extent} {g : Heap u p.extent}
    {q released : List Nat} {es ys : List Event} (x : QueueLog p k h q released es)
    (y : QueueLog p k g q released ys) (same : Topology h g) : es = ys := by
  induction x generalizing u ys with
  | stop => cases y; rfl
  | @step m h off rest released tail b a pick more ih =>
    cases y with
    | @step _ _ _ _ _ _ b' a' pick' more' =>
      have topo : Topology ((unlink_edit k off m rest).heap h a.slot)
          ((unlink_edit k off u rest).heap g a'.slot) :=
        ⟨same.start,same.top,same.blocks,same.lists⟩
      have eq := topo.anchor pick pick'
      subst b'
      rw [ih more' (topo.release pick pick')]
      unfold releaseEvents
      rw [topo.releaseTrace]

theorem QueueLog.bound {k : Nat} {h : Heap m p.extent} {q released : List Nat} {es : List Event}
    (x : QueueLog p k h q released es) : es.length ≤ 20 + 2448*q.length := by
  induction x with
  | @stop _ _ q =>
    cases q <;> simp [stoppedTrace,probeTrace,inspectTrace,sizeTrace,compareTrace] <;> omega
  | @step m h off rest released tail b a pick more ih =>
    let g := (unlink_edit k off m rest).heap h a.slot
    have bound := Quic.HeapFree.RISCV64.release_length (traceBuffers p) g b
    have fixed : (releaseEvents p k off rest g b).length ≤ 2448 := by
      unfold releaseEvents unlinkTrace
      split <;> simp only [probeTrace,List.length_append,inspectTrace,sizeTrace,compareTrace,
        moveBaseTrace,linkTrace,moveHeadTrace,lastTrace,zeroTailTrace,loanTrace,rotateTrace,
        List.length_cons,List.length_nil] <;> omega
    rw [List.length_append,List.length_cons]
    exact Nat.le_trans (Nat.add_le_add fixed ih) (by omega)

end Quic.StreamAdvance.RISCV64
