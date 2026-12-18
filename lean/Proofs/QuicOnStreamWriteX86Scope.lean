import Proofs.QuicOnStreamWriteX86Exit
import Proofs.QuicOnStreamWriteScope

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem entry_scope (e : Loaded load a) : Scoped os.profile a.b (entryLog a.b) := by
  have g := e.geometry
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  have frameSize : Registered.frame os.profile = 72 := by cases os <;> rfl
  have w0 : inside (a.b.scratch os.profile) (a.b.sp - 8) 8 := by
    have pos : (a.b.sp - 8) = a.b.fp os.profile + BitVec.ofNat 64 64 := by
      rw [← frame_eq _ os]
      unfold frameBase
      bv_omega
    rw [pos]
    exact g.frameWord (off := 64) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 0) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr w0))) ?_
  have w1 : inside (a.b.scratch os.profile) (a.b.sp - 16) 8 := by
    have pos : (a.b.sp - 16) = a.b.fp os.profile + BitVec.ofNat 64 56 := by
      rw [← frame_eq _ os]
      unfold frameBase
      bv_omega
    rw [pos]
    exact g.frameWord (off := 56) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr w1))) ?_
  have w2 : inside (a.b.scratch os.profile) (a.b.sp - 24) 8 := by
    have pos : (a.b.sp - 24) = a.b.fp os.profile + BitVec.ofNat 64 48 := by
      rw [← frame_eq _ os]
      unfold frameBase
      bv_omega
    rw [pos]
    exact g.frameWord (off := 48) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr w2))) ?_
  have w3 : inside (a.b.scratch os.profile) (a.b.sp - 32) 8 := by
    have pos : (a.b.sp - 32) = a.b.fp os.profile + BitVec.ofNat 64 40 := by
      rw [← frame_eq _ os]
      unfold frameBase
      bv_omega
    rw [pos]
    exact g.frameWord (off := 40) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr w3))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  have w6 : inside (a.b.scratch os.profile) (frameBase a.b) 8 := by
    have pos : (frameBase a.b) = a.b.fp os.profile + BitVec.ofNat 64 0 := by
      rw [← frame_eq _ os]
      unfold frameBase
      bv_omega
    rw [pos]
    exact g.frameWord (off := 0) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 13) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w6))) ?_
  refine Scoped.cons (g.observed (d := 17) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 21) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 29) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (nested_cell e).1.write))) ?_
  exact Scoped.empty

end Quic.OnStreamWrite.X86_64
