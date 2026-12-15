import Proofs.QuicStreamAckedARM64Return
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


open Quic.HeapFree.Registered (Access)

def accessOK (os : OS) (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead os.profile) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite os.profile) a n

theorem siteBound (g : Geometry os.profile p) (i : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + 4 ≤ 252)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨p.entry + BitVec.ofNat 64 i,4,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := 4)
    (by rw [code_size]; exact fit) (by decide),ok⟩

theorem frameScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 96) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (slot p i) w :=
  stack_room g i w fit pos

theorem requestScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 32) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem fieldScope (g : Geometry os.profile p) {k : Nat} (room : k + 352 ≤ p.extent) (i w : Nat)
    (fit : i+w ≤ 352) (pos : 0 < w) :
    inside p.ram (ptr p k + BitVec.ofNat 64 i) w := by
  simp only [ptr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside_offset g.stateValid (d := k+i) (by change _ ≤ p.extent; omega) pos

theorem firstSafe (g : Geometry os.profile p) :
    ∀ ev ∈ firstTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 0 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 0 16 (by decide) (by decide))
  · apply siteBound g 4 (by decide)
    simp
  · apply siteBound g 8 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 16 16 (by decide) (by decide))
  · apply siteBound g 12 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 32 16 (by decide) (by decide))
  · apply siteBound g 16 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 48 16 (by decide) (by decide))

theorem fieldSafe (g : Geometry os.profile p) :
    ∀ ev ∈ fieldTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [fieldTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 20 (by decide)
    simp
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    simpa using requestScope g 0 16 (by decide) (by decide)
  · apply siteBound g 28 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    exact requestScope g 16 16 (by decide) (by decide)
  · apply siteBound g 32 (by decide)
    simp
  · apply siteBound g 36 (by decide)
    simp
  · apply siteBound g 40 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 88 8 (by decide) (by decide))

theorem testSafe (g : Geometry os.profile p) {stream : Nat} (room : stream + 352 ≤ p.extent) :
    ∀ ev ∈ testTrace p stream, allowed os.profile p ev := by
  intro ev mem
  simp only [testTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 44 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g room 48 8 (by decide) (by decide))
  · apply siteBound g 48 (by decide)
    simp
  · apply siteBound g 52 (by decide)
    simp

theorem returnSafe (g : Geometry os.profile p) :
    ∀ ev ∈ returnTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 228 (by decide)
    simp
  · apply siteBound g 232 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 16 (by decide) (by decide))))
  · apply siteBound g 236 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 16 (by decide) (by decide))))
  · apply siteBound g 240 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 16 16 (by decide) (by decide))))
  · apply siteBound g 244 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 0 16 (by decide) (by decide))))
  · apply siteBound g 248 (by decide)
    simp

end Quic.StreamAcked.ARM64
