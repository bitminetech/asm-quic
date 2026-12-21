import Proofs.QuicFrameAckARM64SaveFrame
import Proofs.QuicFrameAckARM64Exit
import Proofs.QuicFrameAckRestore
import Expected.QuicFrameAckARM64ABI

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

structure Ready (a : Invocation os) (s : Arm64.State) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + 636
  sp : s.sp = a.b.fp os.profile + 0
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+636,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+640,4,[(.read,cell p b 64,16)]⟩,
   ⟨b.entry+644,4,[(.read,cell p b 48,16)]⟩,
   ⟨b.entry+648,4,[(.read,cell p b 32,16)]⟩,
   ⟨b.entry+652,4,[(.read,cell p b 16,16)]⟩,
   ⟨b.entry+656,4,[(.read,cell p b 0,16)]⟩,
   ⟨b.entry+660,4,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 636) (d := 80) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 640) (d := 64) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 644) (d := 48) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 648) (d := 32) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 652) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 656) (d := 0) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 660) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.FrameAck.ARM64
