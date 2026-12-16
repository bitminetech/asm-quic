import Proofs.QuicRefLostRISCV64After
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


def ChildTrace (k : StreamLoss.Registered.Public) (es : List StreamLoss.RVBody.Event) :=
  ∃ nested, StreamLoss.Registered.Nested StreamLoss.RVBody.model.child k nested ∧
    es = StreamLoss.RVBody.model.trace k nested

theorem StreamStart.resume (h : StreamStart a s) (e : Loaded l a)
    (y : StreamEnv a z)
    (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    ∃ es u t, StreamRun a z (answer a) s es u ∧ es.length ≤ 312 ∧
      ChildTrace (h.handoff e y kind live).data.key es ∧
      Steps (buffers a).entry (streamExit (buffers a)) u t ∧
      Returned a t ∧ View (buffers a) (arena a t) (update (arena a a.initial) (req a)) := by
  have f := h.handoff e y kind live
  obtain ⟨c,u,es,start,buf,ph,foot,out,key,w⟩ := h.invoke e y kind live
  obtain ⟨ctrl,pc⟩ := h.after e c start buf ph w.abi w.frame f
  have keep := StreamLoss.RVBody.present_after (c := c) (t := u) w
  rw [start] at keep
  have temps : StreamAdvance.RISCV64.Scratch u := fun q hq => keep q (h.scratch.temps q hq)
  obtain ⟨t,tail,ret,mem⟩ := exit_stream e ctrl temps pc
  refine ⟨es,u,t,⟨c,start,buf,ph,foot,w⟩,w.bound,?_,tail,ret,?_⟩
  · rw [← key];exact w.trace
  have eff : View (buffers a) (arena a u) (update (arena a a.initial) (req a)) := by
    apply f.outputView (result := bytes a u) rfl buf out
    rw [show bytes a u = mappedBytesView c.g.physical u by rw [ph];rfl]
    exact w.result.bytes
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.RISCV64
