import Proofs.QuicHandshakeCompleteX86Det
import Proofs.QuicHandshakeCompleteX86Activate

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

variable {p : Buffers}

open Quic.HeapFree.Registered (Access)

def accessOK (os : OS) (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead os.profile) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite os.profile) a n

theorem siteBound (g : Geometry os.profile p) (i : Nat) (w : Nat) {ops : List (Access × Address × Nat)}
    (fit : i + w ≤ 88) (pos : 0 < w)
    (ok : ∀ op ∈ ops, accessOK os p op) :
    allowed os.profile p ⟨addr p.entry i,w,ops⟩ := by
  exact ⟨inside_offset g.codeValid (d := i) (w := w)
    (by rw [code_size]; exact fit) pos,ok⟩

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

end Quic.HandshakeComplete.Machine.X86_64
