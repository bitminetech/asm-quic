import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Det
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}

def accessOK (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead .linuxRV) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite .linuxRV) a n

theorem siteBound (g : Geometry .linuxRV p) (i : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + 4 ≤ 516)
    (ok : ∀ op ∈ ops, accessOK p op) :
    allowed .linuxRV p (event p i ops) := by
  have h := width_bound (address p.entry i) i
  exact ⟨inside_offset g.codeValid (d := i) (w := fetchWidth (address p.entry i) i)
    (by change i + _ ≤ 516; omega) h.1,ok⟩

theorem requestScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 16) (pos : 0 < w) :
    inside p.input (p.request + BitVec.ofNat 64 i) w :=
  inside_offset g.inputValid fit pos

theorem finalFetch (g : Geometry .linuxRV p) (align : p.entry.toNat % 4 = 0) :
    allowed .linuxRV p (event p 514) := by
  have odd : (address p.entry 514).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address p.entry 514)) 4 = false := by
    change (Int.tmod (Int.ofNat (address p.entry 514).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address p.entry 514).toNat).tmod 4 = Int.ofNat ((address p.entry 514).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address p.entry 514).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address p.entry 514) 514 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 514) = true by decide +kernel]
    rfl
  constructor
  · unfold event
    dsimp only
    rw [len]
    exact inside_offset g.codeValid (d := 514) (by change 514+2 ≤ 516; decide) (by decide)
  · simp [event]

theorem frameScope (g : Geometry .linuxRV p) (i w : Nat)
    (fit : i+w ≤ 192) (pos : 0 < w) : inside (p.stackWrite .linuxRV) (slot p i) w :=
  g.in_frame fit pos

structure Fits (pr : Quic.Put24.Contract.Profile) (p : Buffers) (es : List Event) (n : Nat) : Prop where
  safe : ∀ ev ∈ es, allowed pr p ev
  bound : es.length ≤ n

namespace Fits
variable {pr : Quic.Put24.Contract.Profile} {xs ys : List Event} {m n : Nat}

theorem empty : Fits pr p [] 0 := ⟨by simp,Nat.le_refl _⟩

theorem cat (x : Fits pr p xs m) (y : Fits pr p ys n) : Fits pr p (xs ++ ys) (m+n) := by
  refine ⟨?_,by rw [List.length_append]; exact Nat.add_le_add x.bound y.bound⟩
  intro ev h
  exact (List.mem_append.mp h).elim (x.safe ev) (y.safe ev)

theorem raise (x : Fits pr p xs m) (le : m ≤ n) : Fits pr p xs n :=
  ⟨x.safe,Nat.le_trans x.bound le⟩

theorem branch (c : Prop) [Decidable c] (x : Fits pr p xs m) (y : Fits pr p ys n) :
    Fits pr p (if c then xs else ys) (m+n) := by
  split
  · exact x.raise (Nat.le_add_right _ _)
  · exact y.raise (Nat.le_add_left _ _)

end Fits

theorem callSafe (e : Loaded l a) (k : Site) :
    Fits .linuxRV (buffers a) ([callEvent (buffers a) k]) (1) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  cases k
  · apply siteBound g 52 (by decide)
    simp
  · apply siteBound g 218 (by decide)
    simp
  · apply siteBound g 442 (by decide)
    simp
  · apply siteBound g 462 (by decide)
    simp
  · apply siteBound g 476 (by decide)
    simp

end Quic.DetectLoss.Machine.RISCV64
