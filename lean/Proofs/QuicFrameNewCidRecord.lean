import Proofs.QuicFrameNewCidRequest

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v x : Address} {mem : Bytes} {xs : List Address}

def Records (p : Profile) (b : Buffers) (mem : Bytes) (xs : List Address) :=
  ∀ i, (h : i < xs.length) → wordAt mem (b.staged p + BitVec.ofNat 64 (8*i)) = xs[i]

theorem Records.empty (p : Profile) (b : Buffers) (mem : Bytes) : Records p b mem [] :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Records.push (done : Records p b mem xs) (g : Geometry p b) (w : Address)
    (room : xs.length < 6) (addr : v = b.staged p + BitVec.ofNat 64 (8*xs.length)) :
    Records p b (written mem v w) (xs ++ [w]) := by
  subst v
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h,wordPreserved,done i h]
    rw [g.args_pos _ (by omega),g.args_pos _ (by omega)]
    omega
  · have len := hi
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    have eq : i = xs.length := by omega
    subst i
    rw [wordWritten,List.getElem_append_right (by omega)]
    simp

def argOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 64
  | .linuxRV => 80
  | _ => 32

theorem Geometry.args_absolute (g : Geometry p b) :
    (b.staged p).toNat = (b.fp p).toNat + argOffset p := by
  have room : argOffset p + 48 ≤ frame p := by cases p <;> decide
  exact offset_nat (d := argOffset p) (w := 48) g.frameValid room (by decide)

end Quic.FrameNewCid.Registered
