import Proofs.QuicStreamFrameARM64Prologue
import Proofs.QuicStreamFrameARM64Exit
import Proofs.QuicStreamFrameRestore
import Expected.QuicStreamFrameARM64ABI

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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
  pc : s.pc = a.b.entry + 492
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+492,4,[]⟩,
   ⟨b.entry+496,4,[(.read,cell p b 208,16)]⟩,
   ⟨b.entry+500,4,[(.read,cell p b 192,16)]⟩,
   ⟨b.entry+504,4,[(.read,cell p b 176,16)]⟩,
   ⟨b.entry+508,4,[(.read,cell p b 160,16)]⟩,
   ⟨b.entry+512,4,[(.read,cell p b 144,16)]⟩,
   ⟨b.entry+516,4,[(.read,cell p b 128,16)]⟩,
   ⟨b.entry+520,4,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 492) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 496) (d := 208) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 500) (d := 192) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 504) (d := 176) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 508) (d := 160) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 512) (d := 144) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 516) (d := 128) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 520) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.StreamFrame.ARM64
