import Expected.QuicDiscardSpaceLayout
import Proofs.QuicHeapAllocRegion

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
variable {pr : Profile} {b : Buffers} {w : Region} {f : Address}

/-- Stack reservation at either handshake call. The x86 return slot is
    included in the borrowed 256 bytes below the caller's frame. -/
structure Borrow (pr : Profile) (b : Buffers) (w : Region) (f : Address) : Prop where
  reserved : w.base.toNat + 256 ≤ f.toNat
  returnSlot : b.sp.toNat + pr.stack = f.toNat
  input : inside w b.request 16
  above : f.toNat ≤ b.request.toNat
  valid : w.Valid
  separate : b.ram.Disjoint w

namespace Borrow
variable (h : Borrow pr b w f)
include h

theorem space : totalSize pr ≤ b.sp.toNat := by
  have bound : totalSize pr + pr.stack ≤ 256 := by cases pr <;> decide
  have := h.reserved
  have := h.returnSlot
  omega

theorem stack :
    w.base.toNat ≤ (b.stackRead pr).base.toNat ∧
      (b.stackRead pr).base.toNat + (b.stackRead pr).size = f.toNat := by
  have bound : totalSize pr + pr.stack ≤ 256 := by cases pr <;> decide
  have room := h.space
  have low := h.reserved
  have slot := h.returnSlot
  have k : (BitVec.ofNat 64 (totalSize pr)).toNat = totalSize pr := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room b.sp.isLt)]
  change w.base.toNat ≤ (b.sp - BitVec.ofNat 64 (totalSize pr)).toNat ∧
    (b.sp - BitVec.ofNat 64 (totalSize pr)).toNat + (totalSize pr + pr.stack) = _
  rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 (totalSize pr)).toNat ≤ b.sp.toNat by rwa [k]),k]
  omega

theorem input_in {v} (hit : b.input.Contains v) : w.Contains v :=
  ⟨Nat.le_trans h.input.1 hit.1,Nat.lt_of_lt_of_le hit.2 h.input.2⟩

theorem frame_end : f.toNat ≤ w.base.toNat + w.size :=
  Nat.le_trans h.above (Nat.le_trans (Nat.le_add_right _ _) h.input.2)

theorem stack_in {v} (hit : (b.stackRead pr).Contains v) : w.Contains v :=
  ⟨Nat.le_trans h.stack.1 hit.1,Nat.lt_of_lt_of_le hit.2
    (Nat.le_trans (Nat.le_of_eq h.stack.2) h.frame_end)⟩

theorem read_area {v n} (hit : inside b.input v n ∨ inside (b.stackRead pr) v n) :
    inside w v n := by
  rcases hit with arg | sp
  · exact ⟨Nat.le_trans h.input.1 arg.1,Nat.le_trans arg.2 h.input.2⟩
  · exact ⟨Nat.le_trans h.stack.1 sp.1,Nat.le_trans sp.2
      (Nat.le_trans (Nat.le_of_eq h.stack.2) h.frame_end)⟩

theorem write_area {v n} (hit : inside (b.stackWrite pr) v n) : inside w v n :=
  h.read_area (.inr ⟨hit.1,Nat.le_trans hit.2
    (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩)

theorem write_in {v} (hit : (b.stackWrite pr).Contains v) :
    w.Contains v ∧ v.toNat < f.toNat := by
  have r : (b.stackRead pr).Contains v := ⟨hit.1,Nat.lt_of_lt_of_le hit.2
    (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  exact ⟨h.stack_in r,Nat.lt_of_lt_of_eq r.2 h.stack.2⟩

theorem geom (state : b.ram.Valid) (align : b.state.toNat % 8 = 0 ∧ b.request.toNat % 8 = 0)
    (code : (b.code pr).Valid) (data : b.ram.Disjoint (b.code pr))
    (apart : w.Disjoint (b.code pr)) (ret : ¬ (b.code pr).Contains b.ret) :
    Geometry pr b := by
  refine ⟨align,h.space,state,Nat.le_trans h.input.2 h.valid,?_,code,?_,?_,?_,?_,ret⟩
  · exact Nat.le_trans (Nat.le_of_eq h.stack.2) (Nat.le_trans h.frame_end h.valid)
  · exact fun _ st arg => h.separate _ st (h.input_in arg)
  · exact fun _ st sp => h.separate _ st (h.stack_in sp)
  · intro v arg sp
    exact Nat.not_lt_of_ge (Nat.le_trans h.above arg.1) (Nat.lt_of_lt_of_eq sp.2 h.stack.2)
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact data
    · exact fun _ arg => apart _ (h.input_in arg)
    · exact fun _ sp => apart _ (h.stack_in sp)

end Borrow
end Quic.DiscardSpace.Registered
