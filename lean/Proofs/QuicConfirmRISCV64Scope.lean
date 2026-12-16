import Proofs.QuicConfirmRISCV64Det
import Proofs.QuicConfirmRISCV64Clear

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

variable {p : Buffers}

open Quic.HeapFree.Registered (Access)

def accessOK (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead .linuxRV) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite .linuxRV) a n

theorem siteBound (g : Geometry .linuxRV p) (i : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + 4 ≤ 96)
    (ok : ∀ op ∈ ops, accessOK p op) :
    allowed .linuxRV p (event p i ops) := by
  have h := width_bound (address p.entry i) i
  exact ⟨inside_offset g.codeValid (d := i) (w := fetchWidth (address p.entry i) i)
    (by change i + _ ≤ 96; omega) h.1,ok⟩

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

theorem lastEvent (geo : Geometry .linuxRV p) (aligned : p.entry.toNat % 4 = 0) :
    allowed .linuxRV p (event p 94) := by
  have fit : (p.entry + BitVec.ofNat 64 94).toNat = p.entry.toNat + 94 :=
    offset_nat geo.codeValid (d := 94) (w := 2) (by decide : 94 + 2 ≤ 96) (by decide)
  have odd : (address p.entry 94).toNat % 4 ≠ 0 := by
    rw [address,fit]; omega
  have width : fetchWidth (address p.entry 94) 94 = 2 := by
    rw [fetchWidth,word_aligned_of_toNat,decide_eq_false odd]; rfl
  refine ⟨?_,by simp [event]⟩
  change inside (p.code .linuxRV) (address p.entry 94) (fetchWidth (address p.entry 94) 94)
  rw [width]
  exact inside_offset geo.codeValid (d := 94) (by decide : 94 + 2 ≤ 96) (by decide)

end Quic.Confirm.Machine.RISCV64
