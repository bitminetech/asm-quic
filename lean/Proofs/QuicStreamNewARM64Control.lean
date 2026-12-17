import Proofs.QuicStreamNewARM64Step
import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def frameBase (p : Buffers) := p.sp - 112
def inputCell (p : Buffers) := frameBase p + 96
def outputCell (p : Buffers) := frameBase p + 104

def pushLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 4, [(.write, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 4, 4, []⟩,
   ⟨p.entry + 8, 4, [(.write, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 12, 4, [(.write, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 16, 4, [(.write, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 20, 4, [(.write, frameBase p + 64, 16)]⟩,
   ⟨p.entry + 24, 4, [(.write, frameBase p + 80, 16)]⟩]

def saved (a : Invocation os) : List Address :=
  [reg a.initial 29, reg a.initial 30, reg a.initial 19,
   reg a.initial 20, reg a.initial 21, reg a.initial 22,
   reg a.initial 23, reg a.initial 24, reg a.initial 25,
   reg a.initial 26, reg a.initial 27, reg a.initial 28]

def saveBase (p : Buffers) := frameBase p

structure Control (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : reg s 18 = reg a.initial 18 ∧ s.regs.read 31 = a.initial.regs.read 31
  sp : s.sp = frameBase (buffers a)
  state : reg s 27 = (buffers a).state

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

theorem Control.read (c : Control a m s) (e : Loaded load a) {d : Nat}
    (fit : d + 8 ≤ (buffers a).extent) :
    s.mem.read64 (ptr (buffers a) d) = BitVec.ofNat 64 (readLE m d 8) :=
  (read_word _ _ (e.geometry.stateWord fit)).trans (c.view.read e.geometry fit)

end Quic.StreamNew.ARM64
