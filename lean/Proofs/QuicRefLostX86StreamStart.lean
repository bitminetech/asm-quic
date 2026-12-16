import Proofs.QuicRefLostX86Fill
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

def streamSetup (_p : Buffers) : List Event := []

structure StreamStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .stream s where
  ptr : s.regs.rdi = (livePtr a)
  request : s.regs.rsi = (buffers a).arg os.profile
  packed : Packed a s.mem
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem stream_start (e : Loaded l a) (targets : Targets (buffers a)) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a) ++ [callEvent (buffers a) .stream]) s t ∧
      StreamStart a t := by
  obtain ⟨run,entered,_⟩ := launch_site e targets h.toControl .stream h.pc
  exact ⟨_,run,entered,
    h.ptr,h.arg,h.packed.push _,
    h.stack.trans (pushed_frame e.geometry _ _)⟩

end Quic.RefLost.X86_64
