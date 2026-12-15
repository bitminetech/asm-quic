import Proofs.QuicStreamAckedX86Return
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


open Quic.HeapFree.Registered (Access)

def accessOK (os : OS) (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead os.profile) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite os.profile) a n

theorem siteBound (g : Geometry os.profile p) (i : Nat) (w : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + w ≤ 223) (pos : 0 < w)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨addr p.entry i,w,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := w)
    (by rw [code_size]; exact fit) pos,ok⟩

theorem frameScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 72) (pos : 0 < w) :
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

theorem returnRoom (g : Geometry os.profile p) :
    inside (p.stackRead os.profile) (slot p 72) 8 := by
  have base : slot p 72 = p.sp := by unfold slot frame; bv_omega
  rw [base]
  change (p.stackWrite os.profile).base.toNat ≤ p.sp.toNat ∧
    p.sp.toNat + 8 ≤ (p.stackWrite os.profile).base.toNat + (totalSize os.profile + os.profile.stack)
  have space := g.space
  rw [g.stack_nat,show os.profile.stack = 8 by cases os <;> rfl]
  omega

theorem firstSafe (g : Geometry os.profile p) :
    ∀ ev ∈ firstTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 0 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 64 8 (by decide) (by decide))
  · apply siteBound g 1 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 56 8 (by decide) (by decide))
  · apply siteBound g 2 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 48 8 (by decide) (by decide))
  · apply siteBound g 4 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 40 8 (by decide) (by decide))
  · apply siteBound g 6 4 (by decide) (by decide)
    simp

theorem fieldSafe (g : Geometry os.profile p) :
    ∀ ev ∈ fieldTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [fieldTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 10 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 32 8 (by decide) (by decide))
  · apply siteBound g 15 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    simpa using requestScope g 0 8 (by decide) (by decide)
  · apply siteBound g 18 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 24 8 (by decide) (by decide))
  · apply siteBound g 23 4 (by decide) (by decide)
    simp
  · apply siteBound g 27 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    exact requestScope g 8 8 (by decide) (by decide)
  · apply siteBound g 31 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    exact requestScope g 16 8 (by decide) (by decide)
  · apply siteBound g 35 3 (by decide) (by decide)
    simp

theorem testSafe (g : Geometry os.profile p) {stream : Nat} (room : stream + 352 ≤ p.extent) :
    ∀ ev ∈ testTrace p stream, allowed os.profile p ev := by
  intro ev mem
  simp only [testTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 38 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g room 49 1 (by decide) (by decide))
  · apply siteBound g 42 6 (by decide) (by decide)
    simp

theorem returnSafe (g : Geometry os.profile p) :
    ∀ ev ∈ returnTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 210 2 (by decide) (by decide)
    simp
  · apply siteBound g 212 4 (by decide) (by decide)
    simp
  · apply siteBound g 216 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))
  · apply siteBound g 218 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 8 (by decide) (by decide))))
  · apply siteBound g 220 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 56 8 (by decide) (by decide))))
  · apply siteBound g 221 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))
  · apply siteBound g 222 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (returnRoom g))

end Quic.StreamAcked.X86_64
