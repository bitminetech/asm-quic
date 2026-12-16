import Proofs.QuicRefLostARM64Det
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




open Quic.HeapFree.Registered (Access)

def accessOK (os : OS) (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead os.profile) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite os.profile) a n

theorem siteBound (g : Geometry os.profile p) (i : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + 4 ≤ 332)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨p.entry + BitVec.ofNat 64 i,4,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := 4)
    (by rw [code_size]; exact fit) (by decide),ok⟩

theorem requestScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 24) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem firstTraceSafe (e : Loaded l a) :
    ∀ ev ∈ firstTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 0 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 0 16 (by decide) (by decide))
  · apply siteBound g 4 (by decide); simp
  · apply siteBound g 8 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 16 16 (by decide) (by decide))
  · apply siteBound g 12 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 32 16 (by decide) (by decide))
  · apply siteBound g 16 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 48 16 (by decide) (by decide))

theorem returnTraceSafe (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 308 (by decide); simp
  · apply siteBound g 312 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 16 (by decide) (by decide))))
  · apply siteBound g 316 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 16 (by decide) (by decide))))
  · apply siteBound g 320 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 16 16 (by decide) (by decide))))
  · apply siteBound g 324 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 0 16 (by decide) (by decide))))
  · apply siteBound g 328 (by decide); simp

theorem locateTraceSafe (e : Loaded l a) :
    ∀ ev ∈ locateTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [locateTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 20 (by decide); simp
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (show inside p.input p.request 16 from ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 16 ≤ 24) _⟩))
  · apply siteBound g 28 (by decide); simp
  · apply siteBound g 32 (by decide); simp

theorem callSafe (e : Loaded l a) (k : Site) : allowed os.profile (buffers a) (callEvent (buffers a) k) := by
  let p := buffers a
  have g := e.geometry
  cases k
  · apply siteBound g 68 (by decide)
    simp
  · apply siteBound g 216 (by decide)
    simp
  · apply siteBound g 272 (by decide)
    simp

theorem tagEventSafe (e : Loaded l a) :
    allowed os.profile (buffers a) (tagEvent (buffers a) (frameRef a)) := by
  let p := buffers a
  have g := e.geometry
  apply siteBound g 36 (by decide)
  simp only [List.forall_mem_singleton,accessOK]
  exact by have q := ref_scope e 0 1 (by decide) (by decide); rw [BitVec.add_zero] at q;exact Or.inl q

theorem findSetupSafe (e : Loaded l a) :
    allowed os.profile (buffers a) (findSetup (buffers a)) := by
  let p := buffers a
  have g := e.geometry
  apply siteBound g 212 (by decide); simp

theorem spaceSetupSafe (e : Loaded l a) :
    ∀ ev ∈ spaceSetup (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [spaceSetup,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 60 (by decide); simp
  · apply siteBound g 64 (by decide); simp

theorem streamSetupSafe (_e : Loaded l a) :
    ∀ ev ∈ streamSetup (buffers a), allowed os.profile (buffers a) ev := by
  simp [streamSetup]

end Quic.RefLost.ARM64
