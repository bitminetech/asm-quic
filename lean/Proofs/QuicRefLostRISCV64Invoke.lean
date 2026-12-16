import Expected.QuicRefLostRISCV64StreamRun
import Proofs.QuicStreamLostRISCV64Equal
import Proofs.QuicRefLostRISCV64Attach
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {z : LossLink d}


variable {es : List StreamLoss.RVBody.Event} {v : Address}

theorem StreamRun.raw (h : StreamRun a z v s es t) : streamRaw z (buffers a) v s t := by
  obtain ⟨c,initial,layout,_,_,w⟩ := h
  unfold streamRaw
  rw [← initial,← layout]
  exact w.first

theorem stream_unique {u : RAMMachine} (left : streamRaw z p v s t) (right : streamRaw z p v s u) : t = u :=
  Quic.SetLossTimer.RFC9002.First.unique left right

theorem loss_equal : Equal (StreamLoss.Registered.requirements StreamLoss.RVBody.model) := StreamLoss.RVBody.linux_equal

theorem StreamStart.invoke (h : StreamStart a s) (e : Loaded l a)
    (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    let f := h.handoff e y kind live
    ∃ c : StreamLoss.RVBody.Call, ∃ (t : RAMMachine) (es : List StreamLoss.RVBody.Event),
      c.g.s = s ∧ c.g.d.b = streamBuffers z (buffers a) (answer a) ∧
      c.g.physical = a.physical ∧ c.g.footprint = a.footprint ∧
      c.g.d.output = f.data.output ∧ c.g.d.key = f.data.key ∧ StreamLoss.Registered.Witness StreamLoss.RVBody.model c t es := by
  intro f
  obtain ⟨c,start,buf,ph,foot,out,key⟩ := h.attach e y kind live
  obtain ⟨t,es,w⟩ := loss_equal.terminationAndBounds.1 c
  exact ⟨c,t,es,start,buf,ph,foot,out,key,w⟩

end Quic.RefLost.RISCV64
