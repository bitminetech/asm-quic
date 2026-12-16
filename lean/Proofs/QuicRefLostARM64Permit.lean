import Proofs.QuicRefLostARM64Accept
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {z : LossLink d}


theorem StreamStart.permission (h : StreamStart a s) (e : Loaded l a) (y : StreamEnv a z)
    (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    StreamLoss.ARM64.Permission (streamBuffers z (buffers a) (answer a)) s.mem := by
  let c := streamBuffers z (buffers a) (answer a)
  let p := buffers a
  have g := e.geometry
  have images := (y.installed s.mem h.stack.outside h.stack.executable).2
  have slot := (h.transfer e kind live).slot_inside g
  have ram {v n} (h : inside c.ram v n) : inside p.ram v n :=
    ⟨Nat.le_trans slot.1 h.1,Nat.le_trans h.2 slot.2⟩
  have stack {v n} (h : inside (StreamLoss.ARM64.frame c) v n) :
      inside (p.stackWrite os.profile) v n := by
    have eq : StreamLoss.ARM64.frame c = c.stack os.profile := by cases os <;> rfl
    rw [eq] at h
    have l := h.1
    have r := h.2
    rw [g.child_bottom] at l r
    exact ⟨l,Nat.le_trans r (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩
  refine ⟨images.1,images.2,?_,?_,?_,?_,?_⟩
  · exact fun v n k => h.stack.readable _ _ (e.readable _ _ (.inl (ram k)))
  · intro v n k
    rw [h.stack.writeable]
    exact e.writable _ _ (.inl (ram k))
  · intro v n k
    apply h.stack.readable
    refine e.readable _ _ (.inr (.inr (g.stack_read ?_)))
    exact ⟨Nat.le_trans g.arg_area.1 k.1,Nat.le_trans k.2
      (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) g.arg_area.2)⟩
  · exact fun v n k => h.stack.readable _ _ (e.readable _ _ (.inr (.inr (g.stack_read (stack k)))))
  · intro v n k
    rw [h.stack.writeable]
    exact e.writable _ _ (.inr (stack k))

end Quic.RefLost.ARM64
