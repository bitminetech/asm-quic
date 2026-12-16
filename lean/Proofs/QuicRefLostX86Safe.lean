import Proofs.QuicRefLostX86Det
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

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
    (fit : i + w ≤ 295) (pos : 0 < w)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨addr p.entry i,w,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := w)
    (by rw [code_size]; exact fit) pos,ok⟩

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
  · apply siteBound g 6 4 (by decide) (by decide); simp

theorem returnTraceSafe (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 282 2 (by decide) (by decide); simp
  · apply siteBound g 284 4 (by decide) (by decide); simp
  · apply siteBound g 288 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))
  · apply siteBound g 290 2 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 8 (by decide) (by decide))))
  · apply siteBound g 292 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 56 8 (by decide) (by decide))))
  · apply siteBound g 293 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))
  · apply siteBound g 294 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (returnRoom g))

theorem locateTraceSafe (e : Loaded l a) :
    ∀ ev ∈ locateTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [locateTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 10 3 (by decide) (by decide); simp
  · apply siteBound g 13 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (show inside p.input p.request 8 from ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 24) _⟩))
  · apply siteBound g 16 3 (by decide) (by decide); simp
  · apply siteBound g 19 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (requestScope g 8 8 (by decide) (by decide)))
  · apply siteBound g 23 3 (by decide) (by decide); simp

theorem callSafe (e : Loaded l a) (k : Site) : allowed os.profile (buffers a) (callEvent (buffers a) k) := by
  let p := buffers a
  have g := e.geometry
  cases k
  · apply siteBound g 54 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 201 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 264 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)

theorem tagEventSafe (e : Loaded l a) :
    allowed os.profile (buffers a) (tagEvent (buffers a) (frameRef a)) := by
  let p := buffers a
  have g := e.geometry
  apply siteBound g 26 4 (by decide) (by decide)
  simp only [List.forall_mem_singleton,accessOK]
  exact by have q := ref_scope e 0 1 (by decide) (by decide); rw [BitVec.add_zero] at q;exact Or.inl q

theorem findSetupSafe (e : Loaded l a) :
    allowed os.profile (buffers a) (findSetup (buffers a)) := by
  let p := buffers a
  have g := e.geometry
  apply siteBound g 198 3 (by decide) (by decide); simp

theorem spaceSetupSafe (e : Loaded l a) :
    ∀ ev ∈ spaceSetup (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [spaceSetup,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 47 4 (by decide) (by decide); simp
  · apply siteBound g 51 3 (by decide) (by decide); simp

theorem streamSetupSafe (_e : Loaded l a) :
    ∀ ev ∈ streamSetup (buffers a), allowed os.profile (buffers a) ev := by
  simp [streamSetup]

end Quic.RefLost.X86_64
