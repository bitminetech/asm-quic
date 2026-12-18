import Expected.QuicFrameCloseMachine
import Proofs.QuicFrameCloseDecision

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (written)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b d : Buffers} {x y : Bytes}

theorem SameInput.field (same : SameInput b d x y) (g : Geometry p b) (k : Geometry p d)
    (i : Nat) (hi : i + 8 ≤ 2520) :
    word x (b.state + BitVec.ofNat 64 i) = word y (d.state + BitVec.ofNat 64 i) := by
  have hb := offset_nat g.state (d := i) (w := 8) hi (by decide)
  have hd := offset_nat k.state (d := i) (w := 8) hi (by decide)
  simp only [Buffers.arena] at hb hd
  unfold word readLE
  rw [hb,hd]
  have eq : (fun j : Fin 8 => x (b.state.toNat + i + j.val)) =
      fun j : Fin 8 => y (d.state.toNat + i + j.val) := by
    funext j
    rw [Nat.add_assoc,Nat.add_assoc]
    exact same.state _ (by omega)
  rw [eq]

theorem snapshotEq {a b c d e f g h i j k l : Address}
    (ab : a = b) (cd : c = d) (ef : e = f) (gh : g = h) (ij : i = j) (kl : k = l) :
    Snapshot.mk a c e g i k = Snapshot.mk b d f h j l := by rw [ab,cd,ef,gh,ij,kl]

theorem SameInput.result (same : SameInput b d x y) (g : Geometry p b) (k : Geometry p d) :
    outcome b x = outcome d y := by
  have snap : snapshot b x = snapshot d y := by
    unfold snapshot
    refine snapshotEq ?_ ?_ ?_ ?_ ?_ ?_
    · exact same.field g k 8 (by decide)
    · exact same.field g k 72 (by decide)
    · exact same.clock
    · exact same.field g k 2272 (by decide)
    · exact same.field g k 2280 (by decide)
    · exact same.field g k 2096 (by decide)
  rw [outcome,outcome,snap,same.packet,same.kind]

def matching (b d : Buffers) (u v : Address × Address) :=
  u.2 = v.2 ∧ ∃ i : Nat, u.1.toNat = b.state.toNat + i ∧ v.1.toNat = d.state.toNat + i

theorem sameSlot (g : Geometry p b) (k : Geometry p d) (i : Nat) (hi : i + 8 ≤ 2520) (z : Address) :
    matching b d (b.state + BitVec.ofNat 64 i,z) (d.state + BitVec.ofNat 64 i,z) :=
  ⟨rfl,i,offset_nat g.state (w := 8) hi (by decide),offset_nat k.state (w := 8) hi (by decide)⟩

inductive Paired (r : Address × Address → Address × Address → Prop) : Stores → Stores → Prop where
  | nil : Paired r [] []
  | cons {u v xs ys} (first : r u v) (rest : Paired r xs ys) : Paired r (u::xs) (v::ys)

theorem matchingWrites (g : Geometry p b) (k : Geometry p d) (r : Option Update) :
    Paired (matching b d) (writes b r) (writes d r) := by
  cases r with
  | none => exact .nil
  | some u =>
    unfold writes
    apply Paired.cons (sameSlot g k 88 (by decide) u.reason)
    cases u.drain with
    | none => exact .nil
    | some t =>
      have tail : Paired (matching b d)
          [(b.state+8,t.state),(b.state+72,t.flags),(b.state+2296,t.timers.count),
           (b.state+2336,t.timers.closeAt),(b.state+2304,t.timers.lossAt),(b.state+2344,t.timers.pingAt)]
          [(d.state+8,t.state),(d.state+72,t.flags),(d.state+2296,t.timers.count),
           (d.state+2336,t.timers.closeAt),(d.state+2304,t.timers.lossAt),(d.state+2344,t.timers.pingAt)] :=
        .cons (sameSlot g k 8 (by decide) _) (.cons (sameSlot g k 72 (by decide) _)
          (.cons (sameSlot g k 2296 (by decide) _) (.cons (sameSlot g k 2336 (by decide) _)
            (.cons (sameSlot g k 2304 (by decide) _) (.cons (sameSlot g k 2344 (by decide) _) .nil)))))
      simp only [ConnDrain.connectionWrites]
      cases t.peerError with
      | none => exact tail
      | some z => exact .cons (sameSlot g k 80 (by decide) z) tail

theorem applyMatching {xs ys : Stores}
    (h : Paired (matching b d) xs ys)
    (eq : ∀ j < 2520, view x b.state j = view y d.state j) :
    ∀ j < 2520, view (applyWords x xs) b.state j = view (applyWords y ys) d.state j := by
  induction h generalizing x y with
  | nil => exact eq
  | @cons u v xs ys h _ ih =>
    apply ih (x := written x u.1 u.2) (y := written y v.1 v.2)
    intro j hj
    obtain ⟨value,i,hu,hv⟩ := h
    have e := eq j hj
    unfold view at *
    simp only [written,Write.apply,hu,hv,value,e,Nat.add_assoc,Nat.add_le_add_iff_left,
      Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

theorem SameInput.final (same : SameInput b d x y) (g : Geometry p b) (k : Geometry p d) :
    ∀ j < 2520, view (after b x) b.state j = view (after d y) d.state j := by
  unfold after
  rw [same.result g k]
  exact applyMatching (matchingWrites g k _) same.state

end Quic.FrameClose.Registered
