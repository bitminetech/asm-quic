import Proofs.QuicRefAckedARM64Call
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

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
    (fit : i + 4 ≤ 160)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨p.entry + BitVec.ofNat 64 i,4,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := 4)
    (by rw [code_size]; exact fit) (by decide),ok⟩

theorem frameScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 96) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (slot p i) w :=
  stack_room g i w fit pos

theorem requestScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 8) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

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

theorem returnSafe (g : Geometry os.profile p) :
    ∀ ev ∈ returnTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 136 (by decide)
    simp
  · apply siteBound g 140 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 16 (by decide) (by decide))))
  · apply siteBound g 144 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 16 (by decide) (by decide))))
  · apply siteBound g 148 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 16 16 (by decide) (by decide))))
  · apply siteBound g 152 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 0 16 (by decide) (by decide))))
  · apply siteBound g 156 (by decide)
    simp

theorem locateSafe (g : Geometry os.profile p) :
    ∀ ev ∈ locateTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [locateTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 20 (by decide)
    simp
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (show inside p.input p.request 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · apply siteBound g 28 (by decide)
    simp

theorem callSafe (g : Geometry os.profile p) (k : Site) :
    allowed os.profile p (callEvent p k) := by
  cases k
  · apply siteBound g 56 (by decide)
    simp
  · apply siteBound g 116 (by decide)
    simp
  · apply siteBound g 132 (by decide)
    simp

theorem routeSafe (g : Geometry os.profile p) (k : UInt8) :
    ∀ ev ∈ routeTrace p k, allowed os.profile p ev := by
  intro ev mem
  rw [routeTrace,List.mem_append] at mem
  rcases mem with m | m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · apply siteBound g 36 (by decide)
      simp
    · apply siteBound g 40 (by decide)
      simp
  · split at m
    · contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · apply siteBound g 44 (by decide)
      simp
    · apply siteBound g 48 (by decide)
      simp

theorem openSafe (e : Loaded l a) :
    ∀ ev ∈ openTrace (buffers a) (frameRef a) (tag a), allowed os.profile (buffers a) ev := by
  intro ev mem
  have g := e.geometry
  simp only [openTrace,List.mem_append,List.mem_singleton] at mem
  rcases mem with ((m|m)|rfl)|m
  · exact firstSafe g _ m
  · exact locateSafe g _ m
  · apply siteBound g 32 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))
  · exact routeSafe g _ _ m

end Quic.RefAcked.ARM64
