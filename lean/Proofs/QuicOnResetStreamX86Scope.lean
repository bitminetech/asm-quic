import Proofs.QuicOnResetStreamX86Back
import Proofs.QuicOnResetStreamScope


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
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
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 24 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 7) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 13) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped os.profile a.b (checkLog a.b) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 18) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 25) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem guardLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (guardLog a.b (location a.input 48)) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 27) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 8) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 38) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem prepareLogScope (e : Loaded load a) :
    Scoped os.profile a.b (prepareLog a.b) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 47) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 55) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem decisionLogScope (e : Loaded load a) :
    Scoped os.profile a.b (decisionLog a.b) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 65) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem reloadLogScope (e : Loaded load a) :
    Scoped os.profile a.b (reloadLog a.b) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 67) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 71) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 74) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem peerCodeLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (peerCodeLog a.b (location a.input 56)) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 81) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.maximum.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 56 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem chargeLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (chargeLog a.b (location a.input 312) (totalAddress a.input)) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.sizeCell.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 95) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (deliveredCell a.input e.geometry nz).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 105) (w := 7) (by rw [len];decide) (by decide) (by intro op h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> exact .inr (.inl (totalCell a.input e.geometry nz).hit))) ?_
  exact Scoped.empty

theorem sizeStoreLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (sizeStoreLog a.b (location a.input 312)) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (deliveredCell a.input e.geometry nz).hit)))) ?_
  exact Scoped.empty

theorem signalLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (signalLog a.b (location a.input 48)) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 119) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 123) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 129) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 133) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem dropLogScope (e : Loaded load a) :
    Scoped os.profile a.b (dropLog a.b) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 137) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((nested_cell e).1.write))))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 154 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 149) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (pushed e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 151) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (pushed e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (pushed e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 153) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (return_slot e)))))) ?_
  exact Scoped.empty

theorem setScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (setLog a.b (pointer a.input) (connection a.input)) := by
  exact ((((reloadLogScope e).append (peerCodeLogScope e nz)).append (chargeLogScope e nz)).append
    (sizeStoreLogScope e nz)).append (signalLogScope e nz)

end Quic.OnResetStream.X86_64
