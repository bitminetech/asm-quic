import Proofs.QuicFramesOutARM64Prologue
import Proofs.QuicFramesOutARM64Exit
import Proofs.QuicFramesOutRestore
import Expected.QuicFramesOutARM64ABI

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
  pc : s.pc = a.b.entry + 1172
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1172,4,[]⟩,
   ⟨b.entry+1176,4,[(.read,cell p b 176,16)]⟩,
   ⟨b.entry+1180,4,[(.read,cell p b 160,16)]⟩,
   ⟨b.entry+1184,4,[(.read,cell p b 144,16)]⟩,
   ⟨b.entry+1188,4,[(.read,cell p b 128,16)]⟩,
   ⟨b.entry+1192,4,[(.read,cell p b 112,16)]⟩,
   ⟨b.entry+1196,4,[(.read,cell p b 96,16)]⟩,
   ⟨b.entry+1200,4,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1172) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 1176) (d := 176) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1180) (d := 160) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1184) (d := 144) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1188) (d := 128) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1192) (d := 112) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1196) (d := 96) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1200) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.FramesOut.ARM64
