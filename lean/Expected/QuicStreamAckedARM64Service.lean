import Expected.QuicStreamAckedARM64Insert
import Expected.QuicStreamAckedMotion
import Expected.QuicStreamAdvanceARM64Complete


namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

structure MoveEnv (a : Invocation os) (eng : Engines d (buffers a)) : Prop where
  body : ∀ b, StreamAdvance.ARM64.HasImage (d.load (moveSite b)).actualEntry a.initial.mem
  heap : HeapFree.ARM64.HasImage eng.heap.actualEntry a.initial.mem
  remove : RangesRemove.ARM64.HasImage eng.remove.actualEntry a.initial.mem

def moveArgs (a : Invocation os) (eng : Engines d (buffers a)) (b : Bool) (s : State) :
    StreamAdvance.Registered.Buffers :=
  ⟨(d.load (moveSite b)).actualEntry,eng.heap.actualEntry,
    reg s 0,reg s 1,s.sp,reg s 30,a.extent⟩

def mover (a : Invocation os) (eng : Engines d (buffers a)) (b : Bool) (s : State)
    (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)) :
    StreamAdvance.ARM64.Invocation os :=
  ⟨s,d.load (moveSite b),eng.heap,a.extent,i⟩

end Quic.StreamAcked.ARM64
