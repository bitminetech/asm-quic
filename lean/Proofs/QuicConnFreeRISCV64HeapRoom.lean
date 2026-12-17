import Proofs.QuicConnFreeRISCV64Scope
import Proofs.QuicConnFreeNested

namespace Quic.ConnFree.RISCV64

open Quic.StreamFree (shape)
open Quic.Baseline Quic.ConnFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec)
open Quic.HeapFree.Registered (Event Leases)

variable {profile : Profile} {p : Buffers}

theorem nested (g : Geometry profile p) (sz : Sizes profile p)
    (aligned : p.sp.toNat % 8 = 0) (site : Site) :
    Nested profile p (heapArgs p site) Quic.HeapFree.RISCV64.imageBytes.length 0 := by
  have base : p.stackBase profile = p.sp - 288 := by unfold Buffers.stackBase; rw [sz.stack]; rfl
  have cell : releaseCell p = p.stackBase profile + BitVec.ofNat 64 272 := by
    rw [base]
    unfold releaseCell frameBase
    bv_omega
  have frame : p.sp - 144 = p.stackBase profile + BitVec.ofNat 64 144 := by
    rw [base]
    bv_omega
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have eq := sz.heap
    change heapText profile = _ at eq
    unfold Buffers.callee
    rw [eq]
    rfl
  · change HeapFree.Registered.inside _ (releaseCell p) 8
    rw [cell]
    exact g.frameRead (by rw [sz.stack, sz.caller]; decide) (by decide)
  · change HeapFree.Registered.inside _ (p.sp - 144) 0
    rw [frame]
    have fit := g.frameRead (d := 144) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)
    exact ⟨fit.1, Nat.le_trans (Nat.add_le_add_left (by decide : 0 ≤ 8) _) fit.2⟩
  · change (releaseCell p).toNat % 8 = 0
    rw [cell, base]
    have limit := g.stackNonWrapping
    rw [sz.stack] at limit
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (288 : Address).toNat = 288 by rfl, show (144 : Address).toNat = 144 by rfl]
    omega
  · change (p.sp - 144).toNat + 0 ≤ (releaseCell p).toNat
    rw [cell, base]
    have limit := g.stackNonWrapping
    rw [sz.stack] at limit
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (288 : Address).toNat = 288 by rfl, show (144 : Address).toNat = 144 by rfl]
    omega
  · cases site
    · exact g.site .wrapper (d := 48) (by rw [sz.wrapper]; decide)
    · exact g.site .wrapper (d := 92) (by rw [sz.wrapper]; decide)
    · exact g.site .wrapper (d := 104) (by rw [sz.wrapper]; decide)
    · exact g.site .wrapper (d := 118) (by rw [sz.wrapper]; decide)
    · exact g.site .wrapper (d := 138) (by rw [sz.wrapper]; decide)
    · exact g.site .wrapper (d := 152) (by rw [sz.wrapper]; decide)

theorem heapLog_safe (g : Geometry profile p) (sz : Sizes profile p)
    (aligned : p.sp.toNat % 8 = 0) (site : Site) {off : Nat}
    {m : Bytes} {h : Heap m p.extent} (own : off = 0 ∨ ∃ b, allocatedBlock h off = some b) :
    Scoped profile p (heapLog (heapArgs p site) off (shape h)) ∧
      (heapLog (heapArgs p site) off (shape h)).length ≤ 2400 := by
  have child := nested g sz aligned site
  rcases own with rfl | ⟨b, own⟩
  · rw [heapLog, if_pos rfl]
    refine ⟨?_, by change 4 ≤ 2400; decide⟩
    exact child.scope ((Quic.HeapFree.RISCV64.offset_scope (child.leases g)).append
      (Quic.HeapFree.RISCV64.return_scope (child.leases g)))
  have eq : heapLog (heapArgs p site) off (shape h) = Quic.HeapFree.RISCV64.releaseTrace (heapArgs p site) h b := by
    rw [heapLog, if_neg (Nat.ne_of_gt (Quic.HeapFree.allocatedBlock_pos own).1)]
    exact Quic.StreamFree.RISCV64.heapLog_eq (p := heapArgs p site) (h := h) own
  rw [eq]
  obtain ⟨mem, used, _⟩ := allocatedBlock_spec own
  exact ⟨child.scope (Quic.HeapFree.RISCV64.release_scope (child.leases g) mem used),
    Quic.HeapFree.RISCV64.release_length _ h b⟩

end Quic.ConnFree.RISCV64
