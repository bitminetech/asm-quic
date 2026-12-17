import Proofs.QuicStreamFreeX86Scope
import Proofs.QuicStreamFreeNested

namespace Quic.StreamFree.X86_64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec)
open Quic.HeapFree.Registered (Event Leases)

variable {profile : Profile} {p : Buffers}

theorem nested (g : Geometry profile p) (sz : Sizes profile p)
    (aligned : p.sp.toNat % 8 = 0) (rx : Bool) :
    Nested profile p (heapArgs p rx) Quic.HeapFree.X86_64.image.length 8 := by
  have base : p.stackBase profile = p.sp - 128 := by unfold Buffers.stackBase; rw [sz.stack]; rfl
  have cell : releaseCell p = p.stackBase profile + BitVec.ofNat 64 56 := by
    rw [base]
    unfold releaseCell frameBase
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
  · change HeapFree.Registered.inside _ (p.sp - 128) 8
    rw [← base]
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (by change 8 ≤ stackWritable profile + profile.stack; rw [sz.stack, sz.caller]; decide) _⟩
  · change (releaseCell p).toNat % 8 = 0
    rw [cell, base]
    have limit := g.stackNonWrapping
    rw [sz.stack] at limit
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (128 : Address).toNat = 128 by rfl]
    omega
  · change (p.sp - 128).toNat + 8 ≤ (releaseCell p).toNat
    rw [cell, base]
    have limit := g.stackNonWrapping
    rw [sz.stack] at limit
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (128 : Address).toNat = 128 by rfl]
    omega
  · cases rx
    · exact g.site .wrapper (d := 95) (by rw [sz.wrapper]; decide)
    · exact g.site .wrapper (d := 138) (by rw [sz.wrapper]; decide)

theorem heapLog_safe (g : Geometry profile p) (sz : Sizes profile p)
    (aligned : p.sp.toNat % 8 = 0) (rx : Bool) {off : Nat}
    {m : Bytes} {h : Heap m p.extent} {b : Block} (own : allocatedBlock h off = some b) :
    Scoped profile p (heapLog (heapArgs p rx) off (shape h)) ∧
      (heapLog (heapArgs p rx) off (shape h)).length ≤ 2400 := by
  have child := nested g sz aligned rx
  have eq : heapLog (heapArgs p rx) off (shape h) = Quic.HeapFree.X86_64.releaseTrace (heapArgs p rx) h b :=
    heapLog_eq (p := heapArgs p rx) (h := h) own
  rw [eq]
  obtain ⟨mem, used, _⟩ := allocatedBlock_spec own
  exact ⟨child.scope (Quic.HeapFree.X86_64.release_scope (child.leases g) mem used),
    Quic.HeapFree.X86_64.release_length _ h b⟩

end Quic.StreamFree.X86_64
