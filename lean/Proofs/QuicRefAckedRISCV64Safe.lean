import Proofs.QuicRefAckedRISCV64Call
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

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
    (fit : i + 4 ≤ 132)
    (ok : ∀ op ∈ ops, accessOK p op) :
    allowed .linuxRV p (event p i ops) := by
  have h := width_bound (address p.entry i) i
  exact ⟨inside_offset g.codeValid (d := i) (w := fetchWidth (address p.entry i) i)
    (by change i + _ ≤ 132; omega) h.1,ok⟩

theorem finalFetch (g : Geometry .linuxRV p) (align : p.entry.toNat % 4 = 0) :
    allowed .linuxRV p (event p 130) := by
  have odd : (address p.entry 130).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address p.entry 130)) 4 = false := by
    change (Int.tmod (Int.ofNat (address p.entry 130).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address p.entry 130).toNat).tmod 4 = Int.ofNat ((address p.entry 130).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address p.entry 130).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address p.entry 130) 130 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 130) = true by decide +kernel]
    rfl
  constructor
  · unfold event
    dsimp only
    rw [len]
    exact inside_offset g.codeValid (d := 130) (by change 130+2 ≤ 132; decide) (by decide)
  · simp [event]

theorem frameScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 112) (pos : 0 < w) :
    inside (p.stackWrite .linuxRV) (slot p i) w :=
  g.in_frame fit pos

theorem requestScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 8) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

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

theorem returnSafe (g : Geometry .linuxRV p) (align : p.entry.toNat % 4 = 0) :
    ∀ ev ∈ returnTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 106 (by decide)
    simp
  · apply siteBound g 108 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 0 8 (by decide) (by decide))))
  · apply siteBound g 110 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide))))
  · apply siteBound g 112 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 16 8 (by decide) (by decide))))
  · apply siteBound g 114 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 24 8 (by decide) (by decide))))
  · apply siteBound g 116 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 8 (by decide) (by decide))))
  · apply siteBound g 118 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))
  · apply siteBound g 120 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 8 (by decide) (by decide))))
  · apply siteBound g 122 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 56 8 (by decide) (by decide))))
  · apply siteBound g 124 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))
  · apply siteBound g 126 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 72 8 (by decide) (by decide))))
  · apply siteBound g 128 (by decide)
    simp
  · exact finalFetch g align

theorem locateSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ locateTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [locateTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 22 (by decide)
    simp
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (show inside p.input p.request 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · apply siteBound g 26 (by decide)
    simp

theorem callSafe (g : Geometry .linuxRV p) (k : Site) :
    allowed .linuxRV p (callEvent p k) := by
  cases k
  · apply siteBound g 46 (by decide)
    simp
  · apply siteBound g 90 (by decide)
    simp
  · apply siteBound g 102 (by decide)
    simp

theorem routeSafe (g : Geometry .linuxRV p) (k : UInt8) :
    ∀ ev ∈ routeTrace p k, allowed .linuxRV p ev := by
  intro ev mem
  rw [routeTrace,List.mem_append] at mem
  rcases mem with m | m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · apply siteBound g 32 (by decide)
      simp
    · apply siteBound g 34 (by decide)
      simp
  · split at m
    · contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · apply siteBound g 38 (by decide)
      simp
    · apply siteBound g 40 (by decide)
      simp

theorem openSafe (e : Loaded l a) :
    ∀ ev ∈ openTrace (buffers a) (frameRef a) (tag a), allowed .linuxRV (buffers a) ev := by
  intro ev mem
  have g := e.geometry
  simp only [openTrace,List.mem_append,List.mem_singleton] at mem
  rcases mem with ((m|m)|rfl)|m
  · exact firstSafe g _ m
  · exact locateSafe g _ m
  · apply siteBound g 28 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))
  · exact routeSafe g _ _ m

end Quic.RefAcked.RISCV64
