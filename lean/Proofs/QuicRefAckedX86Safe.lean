import Proofs.QuicRefAckedX86Call
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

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
    (fit : i + w ≤ 124) (pos : 0 < w)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨addr p.entry i,w,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := w)
    (by rw [code_size]; exact fit) pos,ok⟩

theorem frameScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 56) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (slot p i) w :=
  stack_room g i w fit pos

theorem requestScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 8) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem returnRoom (g : Geometry os.profile p) :
    inside (p.stackRead os.profile) (slot p 56) 8 := by
  have base : slot p 56 = p.sp := by unfold slot frame; bv_omega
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
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 0 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 48 8 (by decide) (by decide))
  · apply siteBound g 1 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 40 8 (by decide) (by decide))
  · apply siteBound g 2 4 (by decide) (by decide)
    simp

theorem returnSafe (g : Geometry os.profile p) :
    ∀ ev ∈ returnTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 115 2 (by decide) (by decide)
    simp
  · apply siteBound g 117 4 (by decide) (by decide)
    simp
  · apply siteBound g 121 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))
  · apply siteBound g 122 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 8 (by decide) (by decide))))
  · apply siteBound g 123 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (returnRoom g))

theorem locateSafe (g : Geometry os.profile p) :
    ∀ ev ∈ locateTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [locateTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 6 3 (by decide) (by decide)
    simp
  · apply siteBound g 9 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (show inside p.input p.request 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · apply siteBound g 12 3 (by decide) (by decide)
    simp

theorem callSafe (g : Geometry os.profile p) (k : Site) :
    allowed os.profile p (callEvent p k) := by
  cases k
  · apply siteBound g 32 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 96 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 110 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)

theorem routeSafe (g : Geometry os.profile p) (k : UInt8) :
    ∀ ev ∈ routeTrace p k, allowed os.profile p ev := by
  intro ev mem
  rw [routeTrace,List.mem_append] at mem
  rcases mem with m | m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · apply siteBound g 19 3 (by decide) (by decide)
      simp
    · apply siteBound g 22 2 (by decide) (by decide)
      simp
  · split at m
    · contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · apply siteBound g 24 3 (by decide) (by decide)
      simp
    · apply siteBound g 27 2 (by decide) (by decide)
      simp

theorem openSafe (e : Loaded l a) :
    ∀ ev ∈ openTrace (buffers a) (frameRef a) (tag a), allowed os.profile (buffers a) ev := by
  intro ev mem
  have g := e.geometry
  simp only [openTrace,List.mem_append,List.mem_singleton] at mem
  rcases mem with ((m|m)|rfl)|m
  · exact firstSafe g _ m
  · exact locateSafe g _ m
  · apply siteBound g 15 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))
  · exact routeSafe g _ _ m

end Quic.RefAcked.X86_64
