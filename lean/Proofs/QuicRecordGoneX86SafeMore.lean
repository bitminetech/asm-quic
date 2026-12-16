import Proofs.QuicRecordGoneX86Safe
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)

theorem recordSpace (e : Loaded l a) :
    inside (buffers a).ram (recordPtr a + 18) 1 := by
  have bound : (req a).record+128 ≤ (buffers a).extent := a.input.valid.2.2.2.2.2.2.2.1.2
  have recNat : (record a).toNat = (req a).record := record_nat _ _
  change inside (buffers a).ram ((buffers a).state + record a + 18) 1
  rw [BitVec.add_assoc]
  have eq : record a + 18 = BitVec.ofNat 64 ((req a).record+18) := by
    rw [← recNat,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl
  rw [eq]
  exact inside_offset e.geometry.stateValid (by change (req a).record+18+1 ≤ (buffers a).extent;omega) (by decide)

theorem chooseTraceSafe (e : Loaded l a) :
    ∀ ev ∈ chooseTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [chooseTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 196 3 (by decide) (by decide); simp
  · apply siteBound g 199 5 (by decide) (by decide); simp
  · apply siteBound g 204 3 (by decide) (by decide); simp
  · apply siteBound g 207 2 (by decide) (by decide); simp

theorem lossTraceSafe (e : Loaded l a) :
    ∀ ev ∈ lossTrace (buffers a) os.profile (recordPtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [lossTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 216 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    rw [slot8]; exact Or.inr (frameScope g 40 8 (by decide) (by decide))
  · apply siteBound g 220 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (recordSpace e)
  · apply siteBound g 224 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    rw [slot16]; exact Or.inr (frameScope g 48 8 (by decide) (by decide))

theorem resumeTraceSafe (e : Loaded l a) :
    ∀ ev ∈ resumeTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [resumeTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  · apply siteBound g 214 2 (by decide) (by decide); simp

theorem advanceTraceSafe (e : Loaded l a) :
    ∀ ev ∈ advanceTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [advanceTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 233 6 (by decide) (by decide)
    simp only [List.forall_mem_cons,List.forall_mem_singleton,accessOK]
    refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (g.stack_read (frameScope g 32 8 (by decide) (by decide))))
    · exact Or.inr (frameScope g 32 8 (by decide) (by decide))
    · simp
  · apply siteBound g 239 5 (by decide) (by decide)
    simp only [List.forall_mem_cons,List.forall_mem_singleton,accessOK]
    refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide))))
    · exact Or.inr (frameScope g 8 8 (by decide) (by decide))
    · simp
  · apply siteBound g 244 2 (by decide) (by decide); simp

theorem testTraceSafe (e : Loaded l a) :
    ∀ ev ∈ testTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [testTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 188 6 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide))))
  · apply siteBound g 194 2 (by decide) (by decide); simp

theorem debitTraceSafe (e : Loaded l a) (flag : Bool) :
    ∀ ev ∈ debitTrace (buffers a) (connection a) flag, allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  have full : ev ∈ debitTrace (buffers a) (connection a) false := by
    cases flag
    · exact hit
    · simp only [debitTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false,false_or] at hit ⊢
      grind only
  clear hit
  have hit := full
  simp only [debitTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 60 4 (by decide) (by decide); simp
  · apply siteBound g 64 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.connField 2224 (by decide) (by decide)).area g)
  · apply siteBound g 71 3 (by decide) (by decide); simp
  · apply siteBound g 74 2 (by decide) (by decide); simp
  · apply siteBound g 76 2 (by decide) (by decide); simp
  · apply siteBound g 78 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.connField 2224 (by decide) (by decide)).area g)

theorem countTraceSafe (e : Loaded l a) (flag : Bool) :
    ∀ ev ∈ countTrace (buffers a) (countPtr a) flag, allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  have full : ev ∈ countTrace (buffers a) (countPtr a) false := by
    cases flag
    · exact hit
    · simp only [countTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false,false_or] at hit ⊢
      grind only
  clear hit
  have hit := full
  simp only [countTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 125 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))
  · apply siteBound g 130 4 (by decide) (by decide); simp
  · apply siteBound g 134 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((countField a).area g)
  · apply siteBound g 141 3 (by decide) (by decide); simp
  · apply siteBound g 144 2 (by decide) (by decide); simp
  · apply siteBound g 146 3 (by decide) (by decide); simp
  · apply siteBound g 149 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((countField a).area g)

theorem initTraceSafe (e : Loaded l a) :
    ∀ ev ∈ initTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [initTrace,numberSetup,offsetSetup,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 156 3 (by decide) (by decide); simp
  · apply siteBound g 159 4 (by decide) (by decide); simp
  · apply siteBound g 163 5 (by decide) (by decide); simp
  · apply siteBound g 168 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 8 8 (by decide) (by decide))
  · apply siteBound g 173 4 (by decide) (by decide); simp
  · apply siteBound g 177 3 (by decide) (by decide); simp
  · apply siteBound g 180 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 32 8 (by decide) (by decide))
  · apply siteBound g 185 3 (by decide) (by decide); simp

theorem inFlightTraceSafe (e : Loaded l a) :
    ∀ ev ∈ inFlightTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [inFlightTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 51 7 (by decide) (by decide); simp
  · apply siteBound g 58 2 (by decide) (by decide); simp

theorem elicitingTraceSafe (e : Loaded l a) :
    ∀ ev ∈ elicitingTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [elicitingTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 85 7 (by decide) (by decide); simp
  · apply siteBound g 92 2 (by decide) (by decide); simp

theorem spaceSetupSafe (e : Loaded l a) :
    ∀ ev ∈ spaceSetup (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [spaceSetup,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 94 3 (by decide) (by decide); simp
  · apply siteBound g 97 4 (by decide) (by decide); simp
  · apply siteBound g 101 4 (by decide) (by decide); simp
  · apply siteBound g 105 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 32 8 (by decide) (by decide))
  · apply siteBound g 110 5 (by decide) (by decide); simp
  · apply siteBound g 115 5 (by decide) (by decide); simp

end Quic.RecordGone.X86_64