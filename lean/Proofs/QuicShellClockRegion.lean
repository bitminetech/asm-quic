import Proofs.QuicShellClockPatch
import Expected.QuicShellClockNative

namespace Quic.ShellTime.Clock
open Quic.Baseline
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.ShellClock (Bytes)

variable {a : Profile} {p : Key}

theorem bufferOffset (g : Geometry .clock a p) {i : Nat} (hi : i < 48) :
    (plus p.arg i).toNat = p.arg.toNat + i :=
  offset_nat g.buffer (d := i) (w := 1) (by change i+1 ≤ 48;omega) (by decide)

theorem inBuffer (g : Geometry .clock a p) {i : Nat} (hi : i < 48) :
    (p.buffer .clock).Contains (plus p.arg i) :=
  offset_in g.buffer (show inside (p.buffer .clock) p.arg 48 from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) hi

def remaining (p : Key) (i n : Nat) : Region := ⟨plus p.arg (16+i),n⟩

theorem room (g : Geometry .clock a p) {i n : Nat} (fit : i+n ≤ 32) (positive : 0 < n) :
    (remaining p i n).Valid ∧
    ∀ x, (remaining p i n).Contains x → (p.buffer .clock).Contains x := by
  have eq := bufferOffset g (i := 16+i) (by omega)
  have top : p.arg.toNat + 48 ≤ 2^64 := g.buffer
  change (plus p.arg (16+i)).toNat + n ≤ 2^64 ∧ _
  refine ⟨by omega,?_⟩
  intro x hx
  change (plus p.arg (16+i)).toNat ≤ x.toNat ∧ x.toNat < (plus p.arg (16+i)).toNat+n at hx
  change p.arg.toNat ≤ x.toNat ∧ x.toNat < p.arg.toNat+48
  omega

theorem past (g : Geometry .clock a p) {i n : Nat} (fit : i+n ≤ 32) (positive : 0 < n)
    {j : Nat} (earlier : j < 16+i) : ¬ (remaining p i n).Contains (plus p.arg j) := by
  intro hit
  have h : (plus p.arg (16+i)).toNat ≤ (plus p.arg j).toNat := hit.1
  rw [bufferOffset g (by omega),bufferOffset g (by omega)] at h
  omega

theorem join {xs ys : Bytes} {read : Word → Option (BitVec 8)}
    (left : ∀ i (hi : i < xs.length), read (plus p.arg (16+i)) = some xs[i])
    (right : ∀ i (hi : i < ys.length),
      read (plus (plus p.arg (16+xs.length)) i) = some ys[i]) :
    ∀ i (hi : i < (xs ++ ys).length), read (plus p.arg (16+i)) = some (xs ++ ys)[i] := by
  intro i hi
  rw [List.length_append] at hi
  by_cases small : i < xs.length
  · rw [List.getElem_append_left small,left i small]
  · have eq : plus p.arg (16+i) = plus (plus p.arg (16+xs.length)) (i-xs.length) := by
      unfold plus
      rw [BitVec.add_assoc,← BitVec.ofNat_add,show 16+xs.length+(i-xs.length) = 16+i by omega]
    rw [List.getElem_append_right (by omega),eq]
    exact right _ (by omega)

theorem touchedInside {d : Region} {ans : Answer} {v : Word} {os word byte}
    (out : Written os d word byte ans) (h : touched d ans v) : d.Contains v := by
  cases ans <;> try exact h
  rename_i xs
  have fit : xs.length ≤ d.size := out.1
  exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left fit _)⟩

end Quic.ShellTime.Clock
