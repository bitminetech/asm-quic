import Proofs.QuicRefAckedRISCV64Param
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




def fill (a : Invocation) (m : Bytes) :=
  let p := buffers a
  let q := packet a
  putLocal p (putLocal p (putLocal p m 8 q.start) 16 q.length) 24 q.fin

structure Packed (a : Invocation) (m : Bytes) : Prop where
  stream : getLocal (buffers a) m 0 = answer a
  start : getLocal (buffers a) m 8 = (packet a).start
  length : getLocal (buffers a) m 16 = (packet a).length
  fin : getLocal (buffers a) m 24 = (packet a).fin

structure Filled (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 86
  base : HasWord s 9 (buffers a).state
  packed : Packed a (bytes a s)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  scratch : Scratch s

theorem Params.filled (h : Params a s) (g : Geometry .linuxRV (buffers a))
    (mem : (bytes a t) = fill a (bytes a s)) :
    Spills (buffers a) a.initial (bytes a t) ∧ Packed a (bytes a t) ∧
    MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a t) := by
  let p := buffers a
  let q := packet a
  let u := putLocal p (bytes a s) 8 q.start
  let v := putLocal p u 16 q.length
  rw [mem]
  have first := h.saved.put g 8 (by decide) q.start
  have second := first.put g 16 (by decide) q.length
  have last := second.put g 24 (by decide) q.fin
  have e1 := local_frame g (bytes a s) 8 (by decide) q.start
  have e2 := local_frame g u 16 (by decide) q.length
  have e3 := local_frame g v 24 (by decide) q.fin
  refine ⟨last,⟨?_,?_,?_,local_written g v 24 (by decide) q.fin⟩,
    ((h.stack.trans e1).trans e2).trans e3⟩
  · exact (local_keep g v 24 0 (by decide) (by decide) (by decide) _).trans
      ((local_keep g u 16 0 (by decide) (by decide) (by decide) _).trans
        ((local_keep g (bytes a s) 8 0 (by decide) (by decide) (by decide) _).trans h.first))
  · exact (local_keep g v 24 8 (by decide) (by decide) (by decide) _).trans
      ((local_keep g u 16 8 (by decide) (by decide) (by decide) _).trans
        (local_written g (bytes a s) 8 (by decide) _))
  · exact (local_keep g v 24 16 (by decide) (by decide) (by decide) _).trans
      (local_written g u 16 (by decide) _)

end Quic.RefAcked.RISCV64
