import Proofs.QuicRefLostRISCV64Det
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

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
    (fit : i + 4 ≤ 272)
    (ok : ∀ op ∈ ops, accessOK p op) :
    allowed .linuxRV p (event p i ops) := by
  have h := width_bound (address p.entry i) i
  exact ⟨inside_offset g.codeValid (d := i) (w := fetchWidth (address p.entry i) i)
    (by change i + _ ≤ 272; omega) h.1,ok⟩

theorem finalFetch (g : Geometry .linuxRV p) (align : p.entry.toNat % 4 = 0) :
    allowed .linuxRV p (event p 270) := by
  have odd : (address p.entry 270).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address p.entry 270)) 4 = false := by
    change (Int.tmod (Int.ofNat (address p.entry 270).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address p.entry 270).toNat).tmod 4 = Int.ofNat ((address p.entry 270).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address p.entry 270).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address p.entry 270) 270 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 270) = true by decide +kernel]
    rfl
  constructor
  · unfold event
    dsimp only
    rw [len]
    exact inside_offset g.codeValid (d := 270) (by change 270+2 ≤ 272; decide) (by decide)
  · simp [event]

theorem frameScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 112) (pos : 0 < w) :
    inside (p.stackWrite .linuxRV) (slot p i) w :=
  g.in_frame fit pos

theorem requestScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 24) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem firstTraceSafe (e : Loaded l a) :
    ∀ ev ∈ firstTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [firstTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 0 (by decide); simp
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

theorem returnTraceSafe (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [returnTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 246 (by decide); simp
  · apply siteBound g 248 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 0 8 (by decide) (by decide))))
  · apply siteBound g 250 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide))))
  · apply siteBound g 252 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 16 8 (by decide) (by decide))))
  · apply siteBound g 254 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 24 8 (by decide) (by decide))))
  · apply siteBound g 256 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 32 8 (by decide) (by decide))))
  · apply siteBound g 258 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))
  · apply siteBound g 260 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 48 8 (by decide) (by decide))))
  · apply siteBound g 262 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 56 8 (by decide) (by decide))))
  · apply siteBound g 264 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))
  · apply siteBound g 266 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 72 8 (by decide) (by decide))))
  · apply siteBound g 268 (by decide); simp
  · exact finalFetch g (by rw [buffer_entry e];exact e.codeAligned)

theorem locateTraceSafe (e : Loaded l a) :
    ∀ ev ∈ locateTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [locateTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · apply siteBound g 22 (by decide); simp
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (show inside p.input p.request 8 from ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 24) _⟩))
  · apply siteBound g 26 (by decide); simp
  · apply siteBound g 28 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inl (requestScope g 8 8 (by decide) (by decide)))
  · apply siteBound g 32 (by decide); simp

theorem callSafe (e : Loaded l a) (k : Site) : allowed .linuxRV (buffers a) (callEvent (buffers a) k) := by
  let p := buffers a
  have g := e.geometry
  cases k
  · apply siteBound g 58 (by decide)
    simp
  · apply siteBound g 178 (by decide)
    simp
  · apply siteBound g 218 (by decide)
    simp

theorem tagEventSafe (e : Loaded l a) :
    allowed .linuxRV (buffers a) (tagEvent (buffers a) (frameRef a)) := by
  let p := buffers a
  have g := e.geometry
  apply siteBound g 34 (by decide)
  simp only [List.forall_mem_singleton,accessOK]
  exact by have q := ref_scope e 0 1 (by decide) (by decide); rw [BitVec.add_zero] at q;exact Or.inl q

theorem findSetupSafe (e : Loaded l a) :
    allowed .linuxRV (buffers a) (findSetup (buffers a)) := by
  let p := buffers a
  have g := e.geometry
  apply siteBound g 176 (by decide); simp

theorem spaceSetupSafe (e : Loaded l a) :
    ∀ ev ∈ spaceSetup (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [spaceSetup,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 52 (by decide); simp
  · apply siteBound g 56 (by decide); simp

theorem streamSetupSafe (e : Loaded l a) :
    ∀ ev ∈ streamSetup (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [streamSetup,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  apply siteBound g 216 (by decide); simp

end Quic.RefLost.RISCV64
