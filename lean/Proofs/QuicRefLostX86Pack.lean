import Proofs.QuicRefLostX86Param
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


def fill (a : Invocation os) (m : Mem) :=
  let p := buffers a
  let q := packet a
  putLocal p (putLocal p (putLocal p m 0 q.first) 8 q.stop) 16 q.fin

structure Packed (a : Invocation os) (m : Mem) : Prop where
  start : getLocal (buffers a) m 0 = (packet a).first
  stop : getLocal (buffers a) m 8 = (packet a).stop
  fin : getLocal (buffers a) m 16 = (packet a).fin

structure Filled (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s 264
  ptr : s.regs.rdi = livePtr a
  arg : s.regs.rsi = (buffers a).arg os.profile
  packed : Packed a s.mem
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem Params.filled (h : Params a s) (g : Geometry os.profile (buffers a))
    (mem : t.mem = fill a s.mem) :
    Spills (buffers a) a.initial t.mem ∧ Packed a t.mem ∧
    MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem t.mem := by
  let p := buffers a
  let q := packet a
  let u := putLocal p s.mem 0 q.first
  let v := putLocal p u 8 q.stop
  rw [mem]
  have first := h.saved.put g 0 (by decide) q.first
  have second := first.put g 8 (by decide) q.stop
  have last := second.put g 16 (by decide) q.fin
  have e1 := local_frame g s.mem 0 (by decide) q.first
  have e2 := local_frame g u 8 (by decide) q.stop
  have e3 := local_frame g v 16 (by decide) q.fin
  refine ⟨last,⟨?_,?_,local_written g v 16 (by decide) q.fin⟩,
    ((h.stack.trans e1).trans e2).trans e3⟩
  · exact (local_keep g v 16 0 (by decide) (by decide) (by decide) _).trans
      ((local_keep g u 8 0 (by decide) (by decide) (by decide) _).trans
        (local_written g s.mem 0 (by decide) _))
  · exact (local_keep g v 16 8 (by decide) (by decide) (by decide) _).trans
      (local_written g u 8 (by decide) _)

theorem Packed.push {m : Mem} (h : Packed a m) (v : Address) :
    Packed a (pushed (buffers a) m v) :=
  ⟨(pushed_keep _ m v (i := 0) (by decide)).trans h.start,
    (pushed_keep _ m v (i := 8) (by decide)).trans h.stop,
    (pushed_keep _ m v (i := 16) (by decide)).trans h.fin⟩

end Quic.RefLost.X86_64
