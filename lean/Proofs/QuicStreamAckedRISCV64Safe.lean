import Proofs.QuicStreamAckedRISCV64Return
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


open Quic.HeapFree.Registered (Access)

def accessOK (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead .linuxRV) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite .linuxRV) a n

theorem siteBound (g : Geometry .linuxRV p) (i : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + 4 ≤ 204)
    (ok : ∀ op ∈ ops, accessOK p op) :
    allowed .linuxRV p (event p i ops) := by
  have h := width_bound (address p.entry i) i
  exact ⟨inside_offset g.codeValid (d := i) (w := fetchWidth (address p.entry i) i)
    (by change i + _ ≤ 204; omega) h.1,ok⟩

theorem finalFetch (g : Geometry .linuxRV p) (align : p.entry.toNat % 4 = 0) :
    allowed .linuxRV p (event p 202) := by
  have odd : (address p.entry 202).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address p.entry 202)) 4 = false := by
    change (Int.tmod (Int.ofNat (address p.entry 202).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address p.entry 202).toNat).tmod 4 = Int.ofNat ((address p.entry 202).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address p.entry 202).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address p.entry 202) 202 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 202) = true by decide +kernel]
    rfl
  constructor
  · unfold event
    dsimp only
    rw [len]
    exact inside_offset g.codeValid (d := 202) (by change 202+2 ≤ 204; decide) (by decide)
  · simp [event]

theorem frameScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 112) (pos : 0 < w) :
    inside (p.stackWrite .linuxRV) (slot p i) w :=
  g.in_frame fit pos

theorem requestScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 32) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem fieldScope (g : Geometry .linuxRV p) {k : Nat} (room : k + 352 ≤ p.extent) (i w : Nat)
    (fit : i+w ≤ 352) (pos : 0 < w) :
    inside p.ram (ptr p k + BitVec.ofNat 64 i) w := by
  simp only [ptr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside_offset g.stateValid (d := k + i) (by change _ ≤ p.extent; omega) pos

theorem firstSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ firstTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 0 (by decide)
    simp
  · apply siteBound g 2 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 0 8 (by decide) (by decide))
  · apply siteBound g 4 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 8 8 (by decide) (by decide))
  · apply siteBound g 6 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 16 8 (by decide) (by decide))
  · apply siteBound g 8 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 24 8 (by decide) (by decide))
  · apply siteBound g 10 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 32 8 (by decide) (by decide))
  · apply siteBound g 12 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 40 8 (by decide) (by decide))
  · apply siteBound g 14 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 48 8 (by decide) (by decide))
  · apply siteBound g 16 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 56 8 (by decide) (by decide))
  · apply siteBound g 18 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 64 8 (by decide) (by decide))
  · apply siteBound g 20 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 72 8 (by decide) (by decide))

theorem fieldSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ fieldTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [fieldTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 22 (by decide)
    simp
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    exact requestScope g 0 8 (by decide) (by decide)
  · apply siteBound g 26 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 104 8 (by decide) (by decide))
  · apply siteBound g 28 (by decide)
    simp
  · apply siteBound g 32 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    exact requestScope g 8 8 (by decide) (by decide)
  · apply siteBound g 36 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    exact requestScope g 16 8 (by decide) (by decide)
  · apply siteBound g 40 (by decide)
    simp
  · apply siteBound g 42 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr; apply Or.inl
    exact requestScope g 24 8 (by decide) (by decide)

theorem testSafe (g : Geometry .linuxRV p) {stream : Nat} (room : stream + 352 ≤ p.extent) :
    ∀ ev ∈ testTrace p stream, allowed .linuxRV p ev := by
  intro ev mem
  simp only [testTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 44 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g room 48 8 (by decide) (by decide))
  · apply siteBound g 46 (by decide)
    simp
  · apply siteBound g 48 (by decide)
    simp
  · apply siteBound g 50 (by decide)
    simp
  · apply siteBound g 52 (by decide)
    simp
  · apply siteBound g 56 (by decide)
    simp

theorem returnSafe (g : Geometry .linuxRV p) (align : p.entry.toNat % 4 = 0) :
    ∀ ev ∈ returnTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 178 (by decide)
    simp
  · apply siteBound g 180 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 0 8 (by decide) (by decide))))
  · apply siteBound g 182 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide))))
  · apply siteBound g 184 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 16 8 (by decide) (by decide))))
  · apply siteBound g 186 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 24 8 (by decide) (by decide))))
  · apply siteBound g 188 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 8 (by decide) (by decide))))
  · apply siteBound g 190 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))
  · apply siteBound g 192 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 8 (by decide) (by decide))))
  · apply siteBound g 194 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 56 8 (by decide) (by decide))))
  · apply siteBound g 196 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))
  · apply siteBound g 198 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 72 8 (by decide) (by decide))))
  · apply siteBound g 200 (by decide)
    simp
  · exact finalFetch g align

end Quic.StreamAcked.RISCV64
