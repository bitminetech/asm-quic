import Proofs.QuicTPReadARM64Initial
import Proofs.QuicTPReadARM64Exit
import Proofs.QuicTPReadRestore
import Expected.QuicTPReadARM64ABI

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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
  pc : s.pc = a.b.entry + 1208
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1208,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+1212,4,[(.read,cell p b 64,16)]⟩,
   ⟨b.entry+1216,4,[(.read,cell p b 48,16)]⟩,
   ⟨b.entry+1220,4,[(.read,cell p b 32,16)]⟩,
   ⟨b.entry+1224,4,[(.read,cell p b 16,16)]⟩,
   ⟨b.entry+1228,4,[(.read,cell p b 0,16)]⟩,
   ⟨b.entry+1232,4,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped os.profile a.b (restoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 1208) (d := 80) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1212) (d := 64) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1216) (d := 48) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1220) (d := 32) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1224) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1228) (d := 0) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1232) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def errorEvent (b : Buffers) : Event := ⟨b.entry + 1204,4,[]⟩

theorem failStatus {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 1204 cur wire q) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c [.step (errorEvent a.b)] s t ∧
      Ready a t ∧ reg t 0 = 8 ∧ t.mem = s.mem := by
  have r := atExit0 e h.frame h.live h.pc
  have scope : Scoped os.profile a.b [errorEvent a.b] :=
    .cons (e.geometry.observed (d := 1204) (by rw [size os];decide) (by decide) noAccess) .empty
  refine ⟨exit0 s,.block r scope,⟨h.frame,h.live,?_,h.sp,h.ambient,?_⟩,rfl,rfl⟩
  · change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · exact h.mem.words.saved

end Quic.TPRead.ARM64
