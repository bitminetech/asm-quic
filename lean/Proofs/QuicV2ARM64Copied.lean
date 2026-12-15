import Proofs.QuicV2ARM64Initial
import Proofs.QuicV2ARM64CopyLoop
import Proofs.QuicV2ARM64Stage
import Proofs.QuicV2ARM64SecondLeaf

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t : State}

theorem subApart {p fp : Word} {n off len : Nat} (h : Apart p n fp 144) (bound : off+len ≤ 144) :
    Apart p n (relativeAddress fp off) len := by
  intro i hi j hj
  simpa only [relativeAddress,BitVec.ofNat_add,BitVec.add_assoc] using
    h i hi (off+j) (by omega)

theorem gap (fp : Word) (x y m n : Nat) (lo : x+m ≤ 144) (hi : y+n ≤ 144)
    (sep : x+m ≤ y ∨ y+n ≤ x) :
    Apart (relativeAddress fp x) m (relativeAddress fp y) n := by
  intro i hi j hj
  simpa only [relativeAddress,BitVec.ofNat_add,BitVec.add_assoc] using
    shiftNe (x := fp) (i := x+i) (j := y+j) (by omega) (by omega) (by omega)

theorem copyWork (o m : Memory) (src : Word) (i n : Nat) (h : i+n ≤ 8) (w : Work s m) :
    Work s (copyEffect o src (frameBase s+96) i n m) := by
  induction n generalizing i m with
  | zero => exact w
  | succ n ih => exact ih _ (i+1) (by omega) (w.putByte i (by omega) _)

theorem copyOutside (o m : Memory) (src dst p : Word) (i n : Nat)
    (h : ∀ j, i ≤ j → j < i+n → p ≠ relativeAddress dst j) :
    (copyEffect o src dst i n m).cells p = m.cells p := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    rw [copyEffect,ih _ (i+1) (by intro j lo hi; exact h j (by omega) (by omega))]
    exact if_neg (h i (by omega) (by omega))

theorem copied (o m : Memory) (src dst : Word) (i n j : Nat) (h : i+n ≤ 8)
    (lo : i ≤ j) (hi : j < i+n) :
    (copyEffect o src dst i n m).read8 (relativeAddress dst j) = o.read8 (relativeAddress src j) := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    rw [copyEffect]
    by_cases eq : i = j
    · subst j
      have outside := copyOutside o (m.write8 (relativeAddress dst i) (o.read8 (relativeAddress src i)))
        src dst (relativeAddress dst i) (i+1) n
        (fun j lo hi => shiftNe (by omega) (by omega) (by omega))
      change (copyEffect o src dst (i+1) n
        (m.write8 (relativeAddress dst i) (o.read8 (relativeAddress src i)))).read8 _ = _
      have readEq (p : Word) (m n : Memory) (h : m.cells p = n.cells p) : m.read8 p = n.read8 p := by
        simp only [Memory.read8,h]
      refine (readEq _ _ _ outside).trans ?_
      cases h : m.rawPerm (relativeAddress dst i) <;> simp [Memory.read8,Memory.write8,h]
    · exact ih _ (i+1) (by omega) (by omega) (by omega)

theorem copyWord (o m : Memory) (src fp : Word) (n off : Nat) (h : n ≤ 8)
    (lo : 104 ≤ off) (hi : off ≤ 128) :
    (copyEffect o src (fp+96) 0 n m).read64 (relativeAddress fp off) = m.read64 (relativeAddress fp off) := by
  apply equalRead64
  intro i hi
  apply copyOutside
  intro j _ hj
  exact gap fp off 96 8 8 (by omega) (by decide) (by omega) i hi j (by omega)

theorem cursorCell (k : Public) (j : Nat) :
    relativeAddress (cursor k) j = relativeAddress k.wire (k.first+j) := by
  simp only [relativeAddress,cursor,BitVec.ofNat_add,BitVec.add_assoc]

theorem Call.clipBound (a : Call os) : clipped a.key ≤ 8 := Nat.min_le_left ..
theorem Call.firstBound (a : Call os) : a.key.first ≤ 8 := by
  change Quic.Vget.width _ _ _ ≤ 8
  unfold Quic.Vget.width
  split
  · decide
  · exact (Quic.Vget.width_bounds _).2

theorem Call.cursorNat (a : Call os) (h : a.key.first ≤ a.key.extent.toNat) :
    (cursor a.key).toNat = a.key.wire.toNat + a.key.first := by
  have extent := a.owned.extent
  change a.key.wire.toNat + a.key.extent.toNat < 2^64 at extent
  rw [cursor,relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a.key.first < 2^64),Nat.mod_eq_of_lt (by omega)]

theorem Call.endNat (a : Call os) :
    (a.key.wire + a.key.extent).toNat = a.key.wire.toNat + a.key.extent.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt a.owned.extent

theorem Call.suffix (a : Call os) (j : Nat) (hj : j < clipped a.key) :
    a.key.first+j < min 16 a.key.extent.toNat := by
  have h := a.firstBound
  unfold clipped at hj
  omega

theorem Call.cursorApart (a : Call os) :
    Apart (cursor a.key) (clipped a.key) (frameBase a.s) 144 := by
  intro i hi
  rw [cursorCell]
  exact a.entry.frameWire _ (Nat.lt_min.mp (a.suffix i hi)).2

theorem Call.cursorRead (a : Call os) {m : Memory} (w : Work a.s m) (j : Nat)
    (hj : j < clipped a.key) : m.canRead (relativeAddress (cursor a.key) j) 1 = true := by
  rw [cursorCell]
  exact w.read (a.wireRead _ (a.suffix j hj))

end Quic.V2.ARM64
