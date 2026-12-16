import Proofs.QuicRecordGoneX86Det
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

open Quic.HeapFree.Registered (Access)

def accessOK (os : OS) (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead os.profile) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite os.profile) a n

theorem siteBound (g : Geometry os.profile p) (i : Nat) (w : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + w ≤ 263) (pos : 0 < w)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨addr p.entry i,w,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := w)
    (by rw [code_size]; exact fit) pos,ok⟩

theorem requestScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 24) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem callSafe (e : Loaded l a) (k : Site) : allowed os.profile (buffers a) (callEvent (buffers a) k) := by
  let p := buffers a
  have g := e.geometry
  cases k
  · apply siteBound g 120 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 209 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 228 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)

theorem firstTraceSafe (e : Loaded l a) :
    ∀ ev ∈ firstTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [firstTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 0 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 112 8 (by decide) (by decide))
  · apply siteBound g 1 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 104 8 (by decide) (by decide))
  · apply siteBound g 2 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 96 8 (by decide) (by decide))
  · apply siteBound g 4 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 88 8 (by decide) (by decide))
  · apply siteBound g 6 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 80 8 (by decide) (by decide))
  · apply siteBound g 8 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 72 8 (by decide) (by decide))
  · apply siteBound g 10 4 (by decide) (by decide); simp

theorem returnTraceSafe (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [returnTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 246 2 (by decide) (by decide); simp
  · apply siteBound g 248 4 (by decide) (by decide); simp
  · apply siteBound g 252 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 72 8 (by decide) (by decide))))
  · apply siteBound g 254 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 80 8 (by decide) (by decide))))
  · apply siteBound g 256 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 88 8 (by decide) (by decide))))
  · apply siteBound g 258 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 96 8 (by decide) (by decide))))
  · apply siteBound g 260 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 104 8 (by decide) (by decide))))
  · apply siteBound g 261 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 112 8 (by decide) (by decide))))
  · apply siteBound g 262 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (returnRoom g))

theorem locateTraceSafe (e : Loaded l a) :
    ∀ ev ∈ locateTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [locateTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 14 3 (by decide) (by decide); simp
  · apply siteBound g 17 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (by simpa using requestScope g 0 8 (by decide) (by decide)))
  · apply siteBound g 20 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (requestScope g 8 8 (by decide) (by decide)))
  · apply siteBound g 24 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (requestScope g 16 8 (by decide) (by decide)))
  · apply siteBound g 28 3 (by decide) (by decide); simp
  · apply siteBound g 31 3 (by decide) (by decide); simp

theorem clearTraceSafe (e : Loaded l a) :
    ∀ ev ∈ clearTrace (buffers a) (recordPtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [clearTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 34 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.recordField 16 (by decide) (by decide)).area g)
  · apply siteBound g 38 3 (by decide) (by decide); simp
  · apply siteBound g 41 6 (by decide) (by decide); simp
  · apply siteBound g 47 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.recordField 16 (by decide) (by decide)).area g)

end Quic.RecordGone.X86_64