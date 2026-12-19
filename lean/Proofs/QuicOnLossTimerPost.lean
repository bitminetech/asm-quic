import Expected.QuicOnLossTimerPost
import Proofs.QuicOnLossTimerPeriodGeometry

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.SetLossTimer (Space spaceBase)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {pr : Profile} {p : Buffers} {v w : Address} {m n : Bytes}

theorem View.written_both (h : View p m n) (v w : Address) :
    View p (written m v w) (written n v w) := by
  intro x hx
  simp only [written,Write.apply,h x hx]

theorem Geometry.keep_stack (g : Geometry pr p) (area : inside p.arena v 8)
    {x : Address} (st : inside (p.stack pr) x 8) :
    v.toNat+8 ≤ x.toNat ∨ x.toNat+8 ≤ v.toNat := by
  have d : (Region.mk v 8).Disjoint ⟨x,8⟩ :=
    fun y l r => g.stateApart (by simp) y (submem area l) (submem st r)
  by_cases small : v.toNat ≤ x.toNat
  · have miss := d x
    simp only [Region.Contains] at miss
    omega
  · have miss := d v
    simp only [Region.Contains] at miss
    omega

theorem Geometry.field (g : Geometry pr p) (q : Space) {off : Nat} (fit : off + 8 ≤ 496) :
    inside p.arena (spaceBase p.connection q + BitVec.ofNat 64 off) 8 := by
  have small : Quic.Space.offset q.layout ≤ 1336 := by cases q <;> decide
  rw [spaceBase,BitVec.add_assoc,← BitVec.ofNat_add]
  exact g.connWord (by omega)

theorem Geometry.flag (g : Geometry pr p) (q : Space) :
    inside p.arena (spaceBase p.connection q) 8 := by
  have small : Quic.Space.offset q.layout ≤ 1336 := by cases q <;> decide
  exact g.connWord (off := Quic.Space.offset q.layout) (by omega)

theorem Geometry.cursor (g : Geometry pr p) (q : Space) :
    inside p.arena (Registered.cursor p q) 8 :=
  g.field q (off := 384) (by decide)

theorem Geometry.backoff (g : Geometry pr p) : inside p.arena (backoffAddr p) 8 :=
  g.connWord (off := 2296) (by decide)

theorem View.flag (h : View p m n) (g : Geometry pr p) (q : Space) :
    Word pr p m (spaceBase p.connection q) (flagWord p n q) := by
  have word := h.field g q (off := 0) (by decide) (by decide)
  dsimp only at word
  rw [show spaceBase p.connection q + BitVec.ofNat 64 0 = spaceBase p.connection q
    from BitVec.add_zero _] at word
  exact word

end Quic.OnLossTimer.Registered
