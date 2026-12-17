import Proofs.QuicConnFreeRISCV64Nested

namespace Quic.ConnFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.ConnFree.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {load : Load .linuxRV} {a : Invocation} {child : Quic.StreamFree.RISCV64.Invocation}

open Quic.HeapAlloc (Bytes Heap)
open Quic.StreamFree (shape)

variable {m out : Bytes} {s : Member} {ss : List Member}

structure Matches (a : Invocation) (child : Quic.StreamFree.RISCV64.Invocation)
    (s : Member) (ss : List Member) {m : Bytes} (h : Heap m (buffers a).extent) : Prop
    extends Attached a child where
  layout : child.input.layout = focus a.input.layout s ss
  tx : child.input.tx = s.tx
  rx : child.input.rx = s.rx
  shapeEq : shape child.input.heap = shape h
  view : ∀ i < (buffers a).extent, Quic.StreamFree.RISCV64.original child i = m i

theorem Matches.call {h : Heap m (buffers a).extent} {k : Heap out (buffers a).extent}
    (b : Matches a child s ss h) (e : Loaded load a)
    (remove : Removed a.input.layout s ss h k) :
    let es := streamLog (buffers a) a.input.layout s ss (shape h)
    ∃ t, Path engine .linuxRV (buffers a) (check a) es child.initial t ∧
      Quic.StreamFree.RISCV64.Done child out t ∧ Scoped .linuxRV (buffers a) es ∧
      es.length ≤ 160 + 2424 * s.blocks.length := by
  have eq := b.buffersEq
  have extent : (Quic.StreamFree.RISCV64.buffers child).extent = (buffers a).extent :=
    congrArg (·.extent) eq
  have view : ∀ i < (Quic.StreamFree.RISCV64.buffers child).extent, Quic.StreamFree.RISCV64.original child i = m i := by
    rw [extent]
    exact b.view
  have plan : StreamFree.Plan child.input.layout (Quic.StreamFree.RISCV64.buffers child).extent
      child.input.heap.start .enter m (StreamFree.Registered.operations
        (StreamFree.Registered.publicKey child.input)) .returned out := by
    change StreamFree.Plan child.input.layout (Quic.StreamFree.RISCV64.buffers child).extent
      (shape child.input.heap).start .enter m
      (StreamFree.schedule child.input.layout (Quic.StreamFree.RISCV64.buffers child).extent
        (shape child.input.heap) child.input.tx child.input.rx) .returned out
    rw [b.layout, extent, b.shapeEq, b.tx, b.rx]
    exact remove.plan
  obtain ⟨t, run, done, safe, bound⟩ := Quic.StreamFree.RISCV64.execute_schedule b.loaded view plan
  have head : child.input.layout.prior = [] := by rw [b.layout]; rfl
  have path := b.toAttached.path e head run
  have nested : Includes .linuxRV (buffers a) (Quic.StreamFree.RISCV64.buffers child) := by
    rw [eq]
    exact includes _ e.geometry
  have ok := nested.scope safe
  have key : StreamFree.Registered.publicKey child.input =
      ⟨streamArgs (buffers a), focus a.input.layout s ss, s.tx, s.rx,
        (shape h).start, (shape h).top, (shape h).blocks, (shape h).lists⟩ := by
    change StreamFree.Registered.Public.mk (Quic.StreamFree.RISCV64.buffers child) child.input.layout
      child.input.tx child.input.rx (shape child.input.heap).start (shape child.input.heap).top
        (shape child.input.heap).blocks (shape child.input.heap).lists = _
    rw [eq, b.layout, b.tx, b.rx, b.shapeEq]
  rw [head, b.tx, b.rx] at bound
  rw [key] at path ok bound
  refine ⟨t, path, done, ok, ?_⟩
  simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero, Member.blocks, List.length_append]
    using bound

end Quic.ConnFree.RISCV64
