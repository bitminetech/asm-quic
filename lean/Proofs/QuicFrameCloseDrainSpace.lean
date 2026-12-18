import Proofs.QuicFrameClosePeerSlot
import Proofs.QuicFrameCloseDecoderLink

namespace Quic.FrameClose.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.Put24.Contract (Profile Load)
open Quic.PTOPeriodUncapped (apart extent connectionSize)

variable {p : Profile} {b : Buffers} {v w : Address} {n k : Nat}

theorem coversBase (v : Address) (n : Nat) : inside ⟨v,n⟩ v n := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem separateBytes {r s : Region} (a : r.Valid) (d : s.Valid) (h : r.Disjoint s)
    (x : inside r v n) (y : inside s w k) : Quic.PTOPeriodUncapped.apart v n w k := by
  intro i hi j hj eq
  have hit := offset_in a x hi
  rw [eq] at hit
  exact h _ hit (offset_in d y hj)

theorem flipApart (h : Quic.PTOPeriodUncapped.apart v n w k) : Quic.PTOPeriodUncapped.apart w k v n :=
  fun i hi j hj eq => h j hj i hi eq.symm

theorem childBase (b : Buffers) (p : Profile) :
    b.childSP p - 48 = b.stackBase p := by
  unfold Buffers.childSP Buffers.fp Buffers.stackBase
  rw [BitVec.sub_sub,BitVec.sub_sub]
  cases p <;> rfl

namespace Geometry

variable (g : Geometry p b)
include g

theorem childLow : 48 ≤ (b.childSP p).toNat := by
  have h := g.below
  unfold writable at h
  rw [g.child_nat,g.fp_nat]
  omega

theorem childEnd : (b.stackBase p).toNat + (48 + p.stack) = (b.fp p).toNat := by
  have h := g.below
  rw [g.stack_nat,g.fp_nat]
  unfold writable at *
  omega

theorem childSpace : inside (b.stack p) (b.stackBase p) (48 + p.stack) := by
  have stack := scratchStack p b
  unfold inside writable at *
  omega

theorem childScratch : inside (b.scratch p) (b.stackBase p) 48 := by
  simp only [inside,Buffers.scratch,writable]
  omega

theorem stateExtent : extent b.state connectionSize := ⟨g.stateAlign,g.state⟩
theorem clockExtent : extent b.now 8 := ⟨g.clockAlign,g.clockValid⟩
theorem peerExtent : extent (b.peer p) 8 := ⟨(peerCell g).aligned,(peerCell g).fit⟩

theorem stateClock : Quic.PTOPeriodUncapped.apart b.state connectionSize b.now 8 :=
  flipApart (separateBytes g.clockValid g.state (g.inputs _ (by simp) _ (by simp))
    (coversBase _ _) (coversBase _ _))

theorem stateChild : Quic.PTOPeriodUncapped.apart b.state connectionSize (b.stackBase p) (48 + p.stack) :=
  separateBytes g.state g.stack (g.stateApart (by simp)) (coversBase _ _) g.childSpace

theorem clockChild : Quic.PTOPeriodUncapped.apart b.now 8 (b.stackBase p) (48 + p.stack) :=
  separateBytes g.clockValid g.stack (g.inputs _ (by simp) _ (by simp)) (coversBase _ _) g.childSpace

theorem peerState : Quic.PTOPeriodUncapped.apart (b.peer p) 8 b.state connectionSize :=
  flipApart (separateBytes g.state g.stack (g.stateApart (by simp)) (coversBase _ _) (peerCell g).read)

theorem peerClock : Quic.PTOPeriodUncapped.apart (b.peer p) 8 b.now 8 :=
  flipApart (separateBytes g.clockValid g.stack (g.inputs _ (by simp) _ (by simp))
    (coversBase _ _) (peerCell g).read)

theorem peerChild : Quic.PTOPeriodUncapped.apart (b.peer p) 8 (b.stackBase p) (48 + p.stack) := by
  intro i hi j hj eq
  have left := offset_nat (subvalid g.stack (peerCell g).read) (d := i) (w := 1) hi (by decide)
  have right := offset_nat (subvalid g.stack g.childSpace) (d := j) (w := 1) hj (by decide)
  change (b.peer p + BitVec.ofNat 64 i).toNat = (b.peer p).toNat + i at left
  change (b.stackBase p + BitVec.ofNat 64 j).toNat = (b.stackBase p).toNat + j at right
  rw [eq] at left
  have := g.childEnd
  have := peerFloor g
  omega

theorem codeState {r : Region} (mem : r ∈ b.images p) (h : n ≤ r.size) :
    Quic.PTOPeriodUncapped.apart r.base n b.state connectionSize :=
  flipApart (separateBytes g.state (g.executable mem) (g.stateApart (by simp [mem]))
    (coversBase _ _) ⟨Nat.le_refl _,Nat.add_le_add_left h _⟩)

theorem codeChild {r : Region} (mem : r ∈ b.images p) (h : n ≤ r.size) :
    Quic.PTOPeriodUncapped.apart r.base n (b.stackBase p) (48 + p.stack) :=
  flipApart (separateBytes g.stack (g.executable mem) (g.stackApart mem) g.childSpace
    ⟨Nat.le_refl _,Nat.add_le_add_left h _⟩)

theorem stateField {d : Nat} (small : d + 8 ≤ 2520) :
    inside b.arena (b.state + BitVec.ofNat 64 d) 8 :=
  inside_offset g.state (d := d) small (by decide)

end Geometry
end Quic.FrameClose.Registered
