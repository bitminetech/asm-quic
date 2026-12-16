import Proofs.QuicRecordGoneRISCV64Det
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

open Quic.HeapFree.Registered (Access)

def accessOK (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead .linuxRV) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite .linuxRV) a n

theorem siteBound (g : Geometry .linuxRV p) (i : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + 4 ≤ 240)
    (ok : ∀ op ∈ ops, accessOK p op) :
    allowed .linuxRV p (event p i ops) := by
  have h := width_bound (address p.entry i) i
  exact ⟨inside_offset g.codeValid (d := i) (w := fetchWidth (address p.entry i) i)
    (by change i + _ ≤ 240; omega) h.1,ok⟩

theorem requestScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 24) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem callSafe (e : Loaded l a) (k : Site) : allowed .linuxRV (buffers a) (callEvent (buffers a) k) := by
  let p := buffers a
  have g := e.geometry
  cases k
  · apply siteBound g 126 (by decide)
    simp
  · apply siteBound g 178 (by decide)
    simp
  · apply siteBound g 196 (by decide)
    simp

theorem firstTraceSafe (e : Loaded l a) :
    ∀ ev ∈ firstTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [firstTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 0 (by decide); simp
  · apply siteBound g 2 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 0) (by decide)).1
  · apply siteBound g 4 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 8) (by decide)).1
  · apply siteBound g 6 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 16) (by decide)).1
  · apply siteBound g 8 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 24) (by decide)).1
  · apply siteBound g 10 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 32) (by decide)).1
  · apply siteBound g 12 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 40) (by decide)).1
  · apply siteBound g 14 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 48) (by decide)).1
  · apply siteBound g 16 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 56) (by decide)).1
  · apply siteBound g 18 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 64) (by decide)).1
  · apply siteBound g 20 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 72) (by decide)).1
  · apply siteBound g 22 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 80) (by decide)).1
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 88) (by decide)).1
  · apply siteBound g 26 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (stackFit g (d := 96) (by decide)).1

theorem returnTraceSafe (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [returnTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 206 (by decide); simp
  · apply siteBound g 208 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 0) (by decide)).1))
  · apply siteBound g 210 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 8) (by decide)).1))
  · apply siteBound g 212 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 16) (by decide)).1))
  · apply siteBound g 214 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 24) (by decide)).1))
  · apply siteBound g 216 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 32) (by decide)).1))
  · apply siteBound g 218 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 40) (by decide)).1))
  · apply siteBound g 220 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 48) (by decide)).1))
  · apply siteBound g 222 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 56) (by decide)).1))
  · apply siteBound g 224 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 64) (by decide)).1))
  · apply siteBound g 226 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 72) (by decide)).1))
  · apply siteBound g 228 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 80) (by decide)).1))
  · apply siteBound g 230 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 88) (by decide)).1))
  · apply siteBound g 232 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (stackFit g (d := 96) (by decide)).1))
  · apply siteBound g 234 (by decide); simp
  · apply siteBound g 236 (by decide); simp

theorem locateTraceSafe (e : Loaded l a) :
    ∀ ev ∈ locateTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [locateTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 28 (by decide); simp
  · apply siteBound g 30 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (by simpa using requestScope g 0 8 (by decide) (by decide)))
  · apply siteBound g 32 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (requestScope g 8 8 (by decide) (by decide)))
  · apply siteBound g 36 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (requestScope g 16 8 (by decide) (by decide)))
  · apply siteBound g 40 (by decide); simp
  · apply siteBound g 42 (by decide); simp

theorem clearTraceSafe (e : Loaded l a) :
    ∀ ev ∈ clearTrace (buffers a) (recordPtr a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [clearTrace,Bool.false_eq_true,↓reduceIte,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 44 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.recordField 16 (by decide) (by decide)).area g)
  · apply siteBound g 48 (by decide); simp
  · apply siteBound g 52 (by decide); simp
  · apply siteBound g 54 (by decide); simp
  · apply siteBound g 58 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.recordField 16 (by decide) (by decide)).area g)

end Quic.RecordGone.RISCV64