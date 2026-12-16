import Proofs.QuicRefLostARM64Fill
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def streamSetup (_p : Buffers) : List Event := []

structure StreamStart (a : Invocation os) (s : State) : Prop extends Launched a .stream s where
  ptr : reg s 0 = (livePtr a)
  request : reg s 1 = (buffers a).arg os.profile
  packed : Packed a s.mem
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem stream_start (e : Loaded l a) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a) ++ [callEvent (buffers a) .stream]) s t ∧
      StreamStart a t := by
  obtain ⟨run,entered,_⟩ := launch_site e h.toControl .stream h.pc
  exact ⟨_,run,entered,
    h.ptr,h.arg,h.packed,
    h.stack⟩

end Quic.RefLost.ARM64
