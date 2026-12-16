import Proofs.QuicRefLostRISCV64Param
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




def fill (a : Invocation) (m : Bytes) :=
  let p := buffers a
  let q := packet a
  putLocal p (putLocal p (putLocal p m 0 q.first) 8 q.stop) 16 q.fin

structure Packed (a : Invocation) (m : Bytes) : Prop where
  start : getLocal (buffers a) m 0 = (packet a).first
  stop : getLocal (buffers a) m 8 = (packet a).stop
  fin : getLocal (buffers a) m 16 = (packet a).fin

structure Filled (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 216
  ptr : HasWord s 10 (livePtr a)
  packed : Packed a (bytes a s)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  scratch : Scratch s

theorem Params.filled (h : Params a s) (g : Geometry .linuxRV (buffers a))
    (mem : (bytes a t) = fill a (bytes a s)) :
    Spills (buffers a) a.initial (bytes a t) ∧ Packed a (bytes a t) ∧
    MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a t) := by
  let p := buffers a
  let q := packet a
  let u := putLocal p (bytes a s) 0 q.first
  let v := putLocal p u 8 q.stop
  rw [mem]
  have first := h.saved.put g 0 (by decide) q.first
  have second := first.put g 8 (by decide) q.stop
  have last := second.put g 16 (by decide) q.fin
  have e1 := local_frame g (bytes a s) 0 (by decide) q.first
  have e2 := local_frame g u 8 (by decide) q.stop
  have e3 := local_frame g v 16 (by decide) q.fin
  refine ⟨last,⟨?_,?_,local_written g v 16 (by decide) q.fin⟩,
    ((h.stack.trans e1).trans e2).trans e3⟩
  · exact (local_keep g v 16 0 (by decide) (by decide) (by decide) _).trans
      ((local_keep g u 8 0 (by decide) (by decide) (by decide) _).trans
        (local_written g (bytes a s) 0 (by decide) _))
  · exact (local_keep g v 16 8 (by decide) (by decide) (by decide) _).trans
      (local_written g u 8 (by decide) _)

end Quic.RefLost.RISCV64
