import Proofs.QuicOnEEARM64Prologue
import Proofs.QuicOnEEARM64Exit
import Proofs.QuicOnEERestore
import Expected.QuicOnEEARM64ABI

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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
  pc : s.pc = a.b.entry + 504
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+504,4,[]⟩,
   ⟨b.entry+508,4,[(.read,cell p b 112,16)]⟩,
   ⟨b.entry+512,4,[(.read,cell p b 96,16)]⟩,
   ⟨b.entry+516,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+520,4,[(.read,cell p b 64,16)]⟩,
   ⟨b.entry+524,4,[(.read,cell p b 48,16)]⟩,
   ⟨b.entry+528,4,[(.read,cell p b 32,16)]⟩,
   ⟨b.entry+532,4,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 504) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 508) (d := 112) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 512) (d := 96) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 516) (d := 80) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 520) (d := 64) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 524) (d := 48) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 528) (d := 32) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 532) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnEE.ARM64
