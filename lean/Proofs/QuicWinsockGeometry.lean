import Proofs.QuicWinsock
import Proofs.QuicHeapAllocRegion
import Expected.QuicWinsockPlan

namespace Quic.Winsock
open Quic.Baseline
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

variable {a : Arch} {k : Service} {p : Key}

theorem sub_fit (v : Address) {d : Nat} (h : d ≤ v.toNat) :
    (v - BitVec.ofNat 64 d).toNat = v.toNat - d := by
  have eq : (BitVec.ofNat 64 d).toNat = d := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h v.isLt)
  rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 d).toNat ≤ v.toNat by rwa [eq]),eq]

theorem Geometry.frame_nat (g : Geometry a k p) :
    (p.frame a k).toNat = p.sp.toNat - frameSize a k :=
  sub_fit p.sp (by have := g.low; omega)

theorem Geometry.stack_nat (g : Geometry a k p) :
    (p.stack a k).base.toNat + (p.stack a k).size = p.sp.toNat := by
  have low := g.low
  have f := g.frame_nat
  change (p.frame a k - BitVec.ofNat 64 (p.reserve + a.profile.stack)).toNat + _ = _
  rw [sub_fit _ (by omega)]
  simp only [Key.stack]
  omega

theorem Geometry.stackValid (g : Geometry a k p) : (p.stack a k).Valid := by
  unfold Region.Valid
  rw [g.stack_nat]
  exact Nat.le_of_lt p.sp.isLt

theorem Geometry.room (g : Geometry a k p) (d w : Nat)
    (fit : d + w ≤ frameSize a k) (pos : 0 < w) :
    inside (p.stack a k) (plus (p.frame a k) d) w := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame a k) (frameSize a k)).Valid := by
    change (p.frame a k).toNat + frameSize a k ≤ 2^64
    omega
  have eq : (plus (p.frame a k) d).toNat = (p.frame a k).toNat+d := offset_nat valid fit pos
  have len := g.stack_nat
  change _ + (p.reserve + a.profile.stack + frameSize a k) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega

theorem Geometry.spill (g : Geometry .arm k p) :
    inside (p.stack .arm k) (p.sp-16) 16 := by
  have low := g.low
  have fit : 16 ≤ frameSize .arm k := by cases k <;> decide
  have eq : (p.sp-16).toNat = p.sp.toNat-16 := sub_fit p.sp (d := 16) (by omega)
  have len := g.stack_nat
  change _ + (p.reserve + Arch.arm.profile.stack + frameSize .arm k) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega

theorem Geometry.callSlot (g : Geometry .x86 k p) :
    inside (p.stack .x86 k) (p.frame .x86 k - 8) 8 := by
  have low := g.low
  have stk : Arch.x86.profile.stack = 8 := rfl
  have f := g.frame_nat
  have eq : (p.frame .x86 k-8).toNat = (p.frame .x86 k).toNat-8 :=
    sub_fit _ (d := 8) (by omega)
  have len := g.stack_nat
  change _ + (p.reserve + Arch.x86.profile.stack + frameSize .x86 k) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega

theorem Geometry.safe (g : Geometry a k p) :
    ∀ ev ∈ leadPlan p a k ++ tailPlan p a k, Safe a k p ev := by
  cases a <;> cases k
  · erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.inl (inside_offset g.code (d := 0) (w := 4) (by change 0 + 4 ≤ 40;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.spill⟩,
      ⟨.inl (inside_offset g.code (d := 4) (w := 4) (by change 4 + 4 ≤ 40;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 8) (w := 4) (by change 8 + 4 ≤ 40;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 12) (w := 4) (by change 12 + 4 ≤ 40;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 16) (w := 4) (by change 16 + 4 ≤ 40;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 20) (w := 4) (by change 20 + 4 ≤ 40;decide) (by decide)),by simp⟩,
      ⟨.inr (inside_offset g.stub (d := 0) (w := 4) (by change 0 + 4 ≤ 12;decide) (by decide)),by simp⟩,
      ⟨.inr (inside_offset g.stub (d := 4) (w := 4) (by change 4 + 4 ≤ 12;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩,
      ⟨.inr (inside_offset g.stub (d := 8) (w := 4) (by change 8 + 4 ≤ 12;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 24) (w := 4) (by change 24 + 4 ≤ 40;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 28) (w := 4) (by change 28 + 4 ≤ 40;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 32) (w := 4) (by change 32 + 4 ≤ 40;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.spill⟩,
      ⟨.inl (inside_offset g.code (d := 36) (w := 4) (by change 36 + 4 ≤ 40;decide) (by decide)),by simp⟩⟩
  · erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.inl (inside_offset g.code (d := 0) (w := 4) (by change 0 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.spill⟩,
      ⟨.inl (inside_offset g.code (d := 4) (w := 4) (by change 4 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 8) (w := 4) (by change 8 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 12) (w := 4) (by change 12 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inr (.inr ⟨rfl,⟨Nat.le_refl _,Nat.le_refl _⟩⟩))⟩,
      ⟨.inl (inside_offset g.code (d := 16) (w := 4) (by change 16 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 8 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 20) (w := 4) (by change 20 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (by simpa [plus] using g.room 0 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 24) (w := 4) (by change 24 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 16 4 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 28) (w := 4) (by change 28 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 32) (w := 4) (by change 32 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 36) (w := 4) (by change 36 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 40) (w := 4) (by change 40 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 44) (w := 4) (by change 44 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 48) (w := 4) (by change 48 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 52) (w := 4) (by change 52 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 56) (w := 4) (by change 56 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 60) (w := 4) (by change 60 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inr (inside_offset g.stub (d := 0) (w := 4) (by change 0 + 4 ≤ 12;decide) (by decide)),by simp⟩,
      ⟨.inr (inside_offset g.stub (d := 4) (w := 4) (by change 4 + 4 ≤ 12;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩,
      ⟨.inr (inside_offset g.stub (d := 8) (w := 4) (by change 8 + 4 ≤ 12;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 64) (w := 4) (by change 64 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 8 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 68) (w := 4) (by change 68 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 72) (w := 4) (by change 72 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr ⟨rfl,⟨Nat.le_refl _,Nat.le_refl _⟩⟩⟩,
      ⟨.inl (inside_offset g.code (d := 76) (w := 4) (by change 76 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 80) (w := 4) (by change 80 + 4 ≤ 92;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 84) (w := 4) (by change 84 + 4 ≤ 92;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.spill⟩,
      ⟨.inl (inside_offset g.code (d := 88) (w := 4) (by change 88 + 4 ≤ 92;decide) (by decide)),by simp⟩⟩
  · erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.inl (inside_offset g.code (d := 0) (w := 7) (by change 0 + 7 ≤ 32;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 7) (w := 5) (by change 7 + 5 ≤ 32;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 12) (w := 5) (by change 12 + 5 ≤ 32;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 17) (w := 5) (by change 17 + 5 ≤ 32;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.callSlot⟩,
      ⟨.inr (inside_offset g.stub (d := 0) (w := 6) (by change 0 + 6 ≤ 6;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩,
      ⟨.inl (inside_offset g.code (d := 22) (w := 2) (by change 22 + 2 ≤ 32;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 24) (w := 7) (by change 24 + 7 ≤ 32;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 31) (w := 1) (by change 31 + 1 ≤ 32;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))⟩⟩
  · erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.inl (inside_offset g.code (d := 0) (w := 4) (by change 0 + 4 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 4) (w := 8) (by change 4 + 8 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 72 4 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 12) (w := 3) (by change 12 + 3 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inr (.inr ⟨rfl,⟨Nat.le_refl _,Nat.le_refl _⟩⟩))⟩,
      ⟨.inl (inside_offset g.code (d := 15) (w := 5) (by change 15 + 5 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 20) (w := 5) (by change 20 + 5 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 25) (w := 6) (by change 25 + 6 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 31) (w := 9) (by change 31 + 9 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 32 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 40) (w := 9) (by change 40 + 9 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 40 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 49) (w := 5) (by change 49 + 5 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 54) (w := 5) (by change 54 + 5 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 48 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 59) (w := 9) (by change 59 + 9 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 56 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 68) (w := 9) (by change 68 + 9 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 64 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 77) (w := 5) (by change 77 + 5 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.callSlot⟩,
      ⟨.inr (inside_offset g.stub (d := 0) (w := 6) (by change 0 + 6 ≤ 6;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩,
      ⟨.inl (inside_offset g.code (d := 82) (w := 2) (by change 82 + 2 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 84) (w := 3) (by change 84 + 3 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr ⟨rfl,⟨Nat.le_refl _,Nat.le_refl _⟩⟩⟩,
      ⟨.inl (inside_offset g.code (d := 87) (w := 2) (by change 87 + 2 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 89) (w := 4) (by change 89 + 4 ≤ 94;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 93) (w := 1) (by change 93 + 1 ≤ 94;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))⟩⟩

theorem plan_length (p : Key) (a : Arch) (k : Service) :
    (leadPlan p a k).length + 1 + (tailPlan p a k).length ≤ 27 := by
  cases a <;> cases k <;> simp [leadPlan,tailPlan]

end Quic.Winsock
