import Expected.QuicStreamAckedX86Insert
import Expected.QuicStreamAckedMotion
import Expected.QuicStreamAdvanceX86Complete


namespace Quic.StreamAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

structure MoveEnv (a : Invocation os) (eng : Engines d (buffers a)) : Prop where
  body : ∀ b, readsImage a.initial.mem.read (d.load (moveSite b)).actualEntry
    StreamAdvance.Registered.x86Image
  heap : HeapFree.X86_64.HasImage eng.heap.actualEntry a.initial.mem
  remove : RangesRemove.X86_64.HasImage eng.remove.actualEntry a.initial.mem
  executable : ∀ b v, let c := moveLayout (buffers a) os.profile b
    (c.code os.profile).Contains v ∨ (c.callee os.profile).Contains v ∨
    (c.removal os.profile).Contains v → a.executable v ∧ canonical v = true

def moveArgs (a : Invocation os) (eng : Engines d (buffers a)) (b : Bool) (s : Cpu) :
    StreamAdvance.Registered.Buffers :=
  ⟨(d.load (moveSite b)).actualEntry,eng.heap.actualEntry,
    s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,a.extent⟩

def mover (a : Invocation os) (eng : Engines d (buffers a)) (b : Bool) (s : Cpu)
    (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)) :
    StreamAdvance.X86_64.Invocation os :=
  ⟨s,d.load (moveSite b),eng.heap,a.extent,a.readable,a.writable,a.executable,i⟩

end Quic.StreamAcked.X86_64
