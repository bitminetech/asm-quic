import Proofs.QuicAppFramesARM64Prologue
import Proofs.QuicAppFramesARM64Exit
import Proofs.QuicAppFramesRestore
import Expected.QuicAppFramesARM64ABI

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
  pc : s.pc = a.b.entry + 904
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+904,4,[]⟩,
   ⟨b.entry+908,4,[(.read,cell p b 144,16)]⟩,
   ⟨b.entry+912,4,[(.read,cell p b 128,16)]⟩,
   ⟨b.entry+916,4,[(.read,cell p b 112,16)]⟩,
   ⟨b.entry+920,4,[(.read,cell p b 96,16)]⟩,
   ⟨b.entry+924,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+928,4,[(.read,cell p b 64,16)]⟩,
   ⟨b.entry+932,4,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 904) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 908) (d := 144) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 912) (d := 128) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 916) (d := 112) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 920) (d := 96) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 924) (d := 80) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 928) (d := 64) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 932) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AppFrames.ARM64
