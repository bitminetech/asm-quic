import Expected.QuicStreamAdvanceRISCV64Full
import Expected.QuicStreamAdvanceRISCV64Services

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

/-- Every segment retires wrapper instructions only, or is a complete
    registered leaf execution with the concrete load and borrowed regions. -/
inductive Checked (a : Invocation) (d : Load .linuxRV) :
    List Event → RAMMachine → RAMMachine → Prop where
  | straight {es s t}
      (path : Steps (buffers a).entry (buffers a).heapEntry es s t)
      (localPC : ∀ ev ∈ es, ((buffers a).code .linuxRV).Contains ev.pc) :
      Checked a d es s t
  | release {es t} (c : Quic.HeapFree.RISCV64.Invocation)
      (extent : c.extent = a.extent)
      (map : c.physical = a.physical) (protect : c.footprint = a.footprint)
      (state : reg c.initial .x10 = (buffers a).state)
      (request : reg c.initial .x11 = (buffers a).sp - 32)
      (entry : Quic.HeapFree.RISCV64.LoadedEntry a.callee c)
      (path : Quic.HeapFree.RISCV64.Steps a.callee.actualEntry es c.initial t)
      (back : t.regs.get? .PC = some (Quic.HeapFree.Registered.returnPC a.callee)) :
      Checked a d es c.initial t
  | remove {s t es}
      (q : Quic.RangesRemove.RISCV64.ScalarInputs)
      (entry : Quic.RangesRemove.RISCV64.LoadedEntry d ⟨removeContext a d s, q⟩)
      (path : Quic.RangesRemove.RISCV64.Traced (removeContext a d s) es s t)
      (exactTrace : es = Quic.RangesRemove.RISCV64.callTrace (removeContext a d s))
      (back : t.regs.get? .PC = some (Quic.RangesRemove.Registered.returnPC d)) :
      Checked a d (es.map (removeEvent d.actualEntry)) s t
  | append {s u t xs ys} (left : Checked a d xs s u) (right : Checked a d ys u t) :
      Checked a d (xs ++ ys) s t

end Quic.StreamAdvance.RISCV64
