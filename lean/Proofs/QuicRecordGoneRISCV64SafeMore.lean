import Proofs.QuicRecordGoneRISCV64Safe
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

theorem chooseTraceSafe (e : Loaded l a) :
    ∀ ev ∈ chooseTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [chooseTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 164 (by decide); simp
  · apply siteBound g 168 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 112) (by decide)).1
  · apply siteBound g 170 (by decide); simp
  · apply siteBound g 172 (by decide); simp
  · apply siteBound g 174 (by decide); simp

theorem lossTraceSafe (e : Loaded l a) :
    ∀ ev ∈ lossTrace (buffers a) (recordPtr a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [lossTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 184 (by decide); simp
  · apply siteBound g 188 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    rw [slot8]; exact Or.inr (stackFit g (d := 120) (by decide)).1
  · apply siteBound g 190 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact (record_byte (s := a.initial) e 18 (by decide)).1.2.2
  · apply siteBound g 194 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    rw [slot16]; exact Or.inr (stackFit g (d := 128) (by decide)).1

theorem resumeTraceSafe (e : Loaded l a) :
    ∀ ev ∈ resumeTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [resumeTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  · apply siteBound g 182 (by decide); simp

theorem advanceTraceSafe (e : Loaded l a) :
    ∀ ev ∈ advanceTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [advanceTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 200 (by decide); simp
  · apply siteBound g 202 (by decide); simp
  · apply siteBound g 204 (by decide); simp

theorem testTraceSafe (e : Loaded l a) :
    ∀ ev ∈ testTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [testTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  · apply siteBound g 160 (by decide); simp

theorem debitTraceSafe (e : Loaded l a) (flag : Bool) :
    ∀ ev ∈ debitTrace (buffers a) (connection a) flag, allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  have full : ev ∈ debitTrace (buffers a) (connection a) false := by
    cases flag
    · exact hit
    · simp only [debitTrace,diffTrace,clampTrace,saveTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false,false_or] at hit ⊢
      grind only
  clear hit
  have hit := full
  simp only [debitTrace,diffTrace,clampTrace,saveTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 72 (by decide); simp
  · apply siteBound g 76 (by decide); simp
  · apply siteBound g 80 (by decide); simp
  · apply siteBound g 84 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.connField 2224 (by decide) (by decide)).area g)
  · apply siteBound g 88 (by decide); simp
  · apply siteBound g 92 (by decide); simp
  · apply siteBound g 96 (by decide); simp
  · apply siteBound g 98 (by decide); simp
  · apply siteBound g 102 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.connField 2224 (by decide) (by decide)).area g)

theorem countTraceSafe (e : Loaded l a) (flag : Bool) :
    ∀ ev ∈ countTrace (buffers a) (countPtr a) flag, allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  have full : ev ∈ countTrace (buffers a) (countPtr a) false := by
    cases flag
    · exact hit
    · simp only [countTrace,countRead,Bool.false_eq_true,↓reduceIte,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false,false_or] at hit ⊢
      grind only
  clear hit
  have hit := full
  simp only [countTrace,countRead,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 130 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 120) (by decide)).1))
  · apply siteBound g 132 (by decide); simp
  · apply siteBound g 134 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((countField a).area g)
  · apply siteBound g 138 (by decide); simp
  · apply siteBound g 142 (by decide); simp
  · apply siteBound g 146 (by decide); simp
  · apply siteBound g 148 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((countField a).area g)

theorem initTraceSafe (e : Loaded l a) :
    ∀ ev ∈ initTrace (buffers a) (recordPtr a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [initTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 152 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact (record_byte (s := a.initial) e 20 (by decide)).1.2.2
  · apply siteBound g 156 (by decide); simp

theorem inFlightTraceSafe (e : Loaded l a) :
    ∀ ev ∈ inFlightTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [inFlightTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 62 (by decide); simp
  · apply siteBound g 66 (by decide); simp
  · apply siteBound g 70 (by decide); simp

theorem elicitingTraceSafe (e : Loaded l a) :
    ∀ ev ∈ elicitingTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [elicitingTrace,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 106 (by decide); simp
  · apply siteBound g 110 (by decide); simp

theorem spaceSetupSafe (e : Loaded l a) :
    ∀ ev ∈ spaceSetup (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [spaceSetup,Bool.false_eq_true,↓reduceIte,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 112 (by decide); simp
  · apply siteBound g 116 (by decide); simp
  · apply siteBound g 120 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 112) (by decide)).1
  · apply siteBound g 122 (by decide); simp
  · apply siteBound g 124 (by decide); simp

end Quic.RecordGone.RISCV64