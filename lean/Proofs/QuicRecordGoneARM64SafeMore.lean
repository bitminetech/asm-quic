import Proofs.QuicRecordGoneARM64Safe
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

theorem chooseTraceSafe (e : Loaded l a) :
    ∀ ev ∈ chooseTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [chooseTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 152 (by decide); simp
  · apply siteBound g 156 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 96 8 (by decide) (by decide))
  · apply siteBound g 160 (by decide); simp
  · apply siteBound g 164 (by decide); simp
  · apply siteBound g 168 (by decide); simp

theorem lossTraceSafe (e : Loaded l a) :
    ∀ ev ∈ lossTrace (buffers a) os.profile, allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [lossTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 180 (by decide); simp
  · apply siteBound g 184 (by decide); simp
  · apply siteBound g 188 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    rw [slot8]; exact Or.inr (frameScope g 104 16 (by decide) (by decide))

theorem resumeTraceSafe (e : Loaded l a) :
    ∀ ev ∈ resumeTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [resumeTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  · apply siteBound g 176 (by decide); simp

theorem advanceTraceSafe (e : Loaded l a) :
    ∀ ev ∈ advanceTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [advanceTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 196 (by decide); simp
  · apply siteBound g 200 (by decide); simp
  · apply siteBound g 204 (by decide); simp

theorem testTraceSafe (e : Loaded l a) :
    ∀ ev ∈ testTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [testTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  · apply siteBound g 148 (by decide); simp

theorem debitTraceSafe (e : Loaded l a) :
    ∀ ev ∈ debitTrace (buffers a) (connection a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [debitTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 68 (by decide); simp
  · apply siteBound g 72 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.connField 2224 (by decide) (by decide)).area g)
  · apply siteBound g 76 (by decide); simp
  · apply siteBound g 80 (by decide); simp
  · apply siteBound g 84 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.connField 2224 (by decide) (by decide)).area g)

theorem countTraceSafe (e : Loaded l a) :
    ∀ ev ∈ countTrace (buffers a) (countPtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [countTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 116 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 104 8 (by decide) (by decide))))
  · apply siteBound g 120 (by decide); simp
  · apply siteBound g 124 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((countField a).area g)
  · apply siteBound g 128 (by decide); simp
  · apply siteBound g 132 (by decide); simp
  · apply siteBound g 136 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((countField a).area g)

theorem initTraceSafe (e : Loaded l a) :
    ∀ ev ∈ initTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [initTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 140 (by decide); simp
  · apply siteBound g 144 (by decide); simp

theorem inFlightTraceSafe (e : Loaded l a) :
    ∀ ev ∈ inFlightTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [inFlightTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 60 (by decide); simp
  · apply siteBound g 64 (by decide); simp

theorem elicitingTraceSafe (e : Loaded l a) :
    ∀ ev ∈ elicitingTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [elicitingTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 88 (by decide); simp
  · apply siteBound g 92 (by decide); simp

theorem spaceSetupSafe (e : Loaded l a) :
    ∀ ev ∈ spaceSetup (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [spaceSetup,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 96 (by decide); simp
  · apply siteBound g 100 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 96 8 (by decide) (by decide))
  · apply siteBound g 104 (by decide); simp
  · apply siteBound g 108 (by decide); simp

end Quic.RecordGone.ARM64