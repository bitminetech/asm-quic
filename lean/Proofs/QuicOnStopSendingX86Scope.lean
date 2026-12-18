import Proofs.QuicOnStopSendingX86Back
import Proofs.QuicOnStopSendingScope


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 24) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem pushed (e : Loaded load a) (d : Nat) (fit : 8 ≤ d) (hi : d ≤ 24) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (24-d) := by
    unfold frameBase
    have eq : BitVec.ofNat 64 d + BitVec.ofNat 64 (24-d) = 24 := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (show d ≤ 24 by omega)]; rfl
    rw [← eq]; bv_omega
  rw [addr]
  exact localCell e _ _ (by omega) (by decide)

theorem pushLogScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 24 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 7) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.maximum.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped os.profile a.b (checkLog a.b) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 19) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 23) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem guardLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (guardLog a.b (location a.input 48)) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 31) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 35) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 41) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem put56LogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (put56Log a.b (location a.input 56)) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 43) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 56 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem put64LogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (put64Log a.b (location a.input 64)) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 47) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 64 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem put48LogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (put48Log a.b (location a.input 48)) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem resetLogScope (e : Loaded load a) :
    Scoped os.profile a.b (resetLog a.b) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 51) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem extraLogScope (e : Loaded load a) :
    Scoped os.profile a.b (extraLog a.b) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dropLogScope (e : Loaded load a) :
    Scoped os.profile a.b (dropLog a.b) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 74) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 77) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 81) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 91 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (pushed e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (pushed e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 89) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (pushed e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (return_slot e)))))) ?_
  exact Scoped.empty

theorem setScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (setLog a.b (pointer a.input) (told a.input)) := by
  refine Scoped.append (Scoped.append (Scoped.append (put56LogScope e nz) (put64LogScope e nz)) ?_)
    (put48LogScope e nz)
  apply Scoped.append (resetLogScope e)
  split
  · exact Scoped.empty
  · exact extraLogScope e

end Quic.OnStopSending.X86_64
