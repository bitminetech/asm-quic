import Proofs.QuicFrameNewCidSlot
import Proofs.QuicStreamFreeSaved

namespace Quic.FrameNewCid.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (Spill written wordAt wordPreserved submem)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamDropRx (readLE_agree)

variable {b : Buffers} {p : Profile} {mem m : Bytes} {v x : Address}

def edit (m : Bytes) (v : Address) (x : UInt8) : Bytes :=
  fun a => if a = v.toNat then x else m a

theorem View.store (h : View b mem m) (v w : Address) :
    View b (written mem v w) (written m v w) := by
  intro x hx
  simp only [written,Write.apply,h x hx]

theorem View.edit (h : View b mem m) (v : Address) (w : UInt8) :
    View b (Registered.edit mem v w) (Registered.edit m v w) := by
  intro x hx
  simp only [Registered.edit,h x hx]

theorem stack_apart (g : Geometry p b)
    (allowed : inside b.arena v 8 ∨ inside b.answer v 8) (slot : inside (b.stack p) x 8) :
    v.toNat + 8 ≤ x.toNat ∨ x.toNat + 8 ≤ v.toNat := by
  have sep : ∀ y : Address, v.toNat ≤ y.toNat ∧ y.toNat < v.toNat+8 →
      x.toNat ≤ y.toNat ∧ y.toNat < x.toNat+8 → False := by
    intro y a c
    have stack := submem slot (x := y) c
    rcases allowed with ok|ok
    · exact g.stateSep _ (by simp) y (submem ok a) stack
    · exact g.outputSep _ (by simp) y (submem ok a) stack
  have hx : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) := fun h => sep x h (by omega)
  have hv : ¬ (x.toNat ≤ v.toNat ∧ v.toNat < x.toNat+8) := fun h => sep v (by omega) h
  omega

theorem edit_keep (g : Geometry p b) (allowed : b.arena.Contains v)
    (slot : inside (b.stack p) x 8) (w : UInt8) :
    wordAt (edit mem v w) x = wordAt mem x := by
  have sep : ¬ (x.toNat ≤ v.toNat ∧ v.toNat < x.toNat+8) :=
    fun a => g.stateSep _ (by simp) v allowed (submem slot a)
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  exact if_neg (by omega)

theorem outputCell (g : Geometry p b) (d : Nat) (bound : d + 8 ≤ 16)
    (multiple : d % 8 = 0) : LimitCell b.answer (b.output + BitVec.ofNat 64 d) :=
  limitCell g.answer (v := b.output) (n := 16) ⟨Nat.le_refl _,Nat.le_refl _⟩
    g.outputAlign d bound multiple

def saveWord (b : Buffers) (m : Bytes) (d val : Nat) : Bytes :=
  written m (slotBase b + BitVec.ofNat 64 d) (BitVec.ofNat 64 val)

theorem saveWord_view (g : Geometry p b) (d val : Nat) (bound : d+8 ≤ 2520)
    (small : val < 2^64) :
    view (saveWord b m d val) b.state = putWord (view m b.state) (b.conn + d) val := by
  funext i
  simp only [saveWord,view,written,putWord,Write.apply,g.slot_address d bound,nat64 small]
  split <;> rename_i h
  · rw [if_pos (by omega : b.conn + d ≤ i ∧ i < b.conn + d + 8)]
    rw [show b.state.toNat + i - (b.state.toNat + (b.conn + d)) = i - (b.conn+d) by omega]
  · rw [if_neg (by omega : ¬ (b.conn + d ≤ i ∧ i < b.conn + d + 8))]

def saveDecision (b : Buffers) (m : Bytes) (floor queued : Nat) :=
  saveWord b (saveWord b m 216 floor) 224 queued

def report (b : Buffers) (m : Bytes) (error next : Nat) :=
  written (written m b.output (BitVec.ofNat 64 error)) (b.output+8) (BitVec.ofNat 64 next)

end Quic.FrameNewCid.Registered
