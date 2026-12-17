import Proofs.QuicStreamNewX86Step
import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def frameBase (p : Buffers) := p.sp - 104
def inputCell (p : Buffers) := frameBase p + 32
def outputCell (p : Buffers) := frameBase p + 40

def pushLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 1, [(.write, p.sp - 8, 8)]⟩,
   ⟨p.entry + 1, 1, [(.write, p.sp - 16, 8)]⟩,
   ⟨p.entry + 2, 2, [(.write, p.sp - 24, 8)]⟩,
   ⟨p.entry + 4, 2, [(.write, p.sp - 32, 8)]⟩,
   ⟨p.entry + 6, 2, [(.write, p.sp - 40, 8)]⟩,
   ⟨p.entry + 8, 2, [(.write, p.sp - 48, 8)]⟩]

def saved (a : Invocation os) : List Address :=
  [a.initial.regs.r15, a.initial.regs.r14, a.initial.regs.r13,
   a.initial.regs.r12, a.initial.regs.rbp, a.initial.regs.rbx]

def saveBase (p : Buffers) := frameBase p+56

structure Control (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = frameBase (buffers a)
  state : s.regs.r15 = (buffers a).state

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

theorem Control.read (c : Control a m s) (e : Loaded load a) {d : Nat}
    (fit : d + 8 ≤ (buffers a).extent) :
    s.mem.readSize .q (ptr (buffers a) d) = BitVec.ofNat 64 (readLE m d 8) :=
  (read_word _ _ (e.geometry.stateWord fit)).trans (c.view.read e.geometry fit)

end Quic.StreamNew.X86_64
