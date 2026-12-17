import Proofs.QuicShellNow
import Proofs.QuicWinsockGeometry
import Expected.QuicShellNowPlan

namespace Quic.ShellNow
open Quic.Baseline
open Quic.Winsock (Arch plus sub_fit)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

variable {a : Arch} {p : Key}

theorem Geometry.frame_nat (g : Geometry a p) :
    (p.frame a).toNat = p.sp.toNat - frameSize a :=
  sub_fit p.sp (by have := g.low; omega)

theorem Geometry.stack_nat (g : Geometry a p) :
    (p.stack a).base.toNat + (p.stack a).size = p.sp.toNat := by
  have low := g.low
  have f := g.frame_nat
  change (p.frame a - BitVec.ofNat 64 (p.reserve + a.profile.stack)).toNat + _ = _
  rw [sub_fit _ (by omega)]
  simp only [Key.stack]
  omega

theorem Geometry.stackValid (g : Geometry a p) : (p.stack a).Valid := by
  unfold Region.Valid
  rw [g.stack_nat]
  exact Nat.le_of_lt p.sp.isLt

theorem Geometry.room (g : Geometry a p) (d w : Nat)
    (fit : d + w ≤ frameSize a) (pos : 0 < w) :
    inside (p.stack a) (plus (p.frame a) d) w := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame a) (frameSize a)).Valid := by
    change (p.frame a).toNat + frameSize a ≤ 2^64
    omega
  have eq : (plus (p.frame a) d).toNat = (p.frame a).toNat+d := offset_nat valid fit pos
  have len := g.stack_nat
  change _ + (p.reserve + a.profile.stack + frameSize a) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega

theorem Geometry.spill (g : Geometry .arm p) :
    inside (p.stack .arm) (p.sp-16) 16 := by
  have low := g.low
  have fit : 16 ≤ frameSize .arm := by decide
  have eq : (p.sp-16).toNat = p.sp.toNat-16 := sub_fit p.sp (d := 16) (by omega)
  have len := g.stack_nat
  change _ + (p.reserve + Arch.arm.profile.stack + frameSize .arm) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega

theorem Geometry.callSlot (g : Geometry .x86 p) :
    inside (p.stack .x86) (p.frame .x86 - 8) 8 := by
  have low := g.low
  have stk : Arch.x86.profile.stack = 8 := rfl
  have f := g.frame_nat
  have eq : (p.frame .x86-8).toNat = (p.frame .x86).toNat-8 :=
    sub_fit _ (d := 8) (by omega)
  have len := g.stack_nat
  change _ + (p.reserve + Arch.x86.profile.stack + frameSize .x86) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega

theorem Geometry.safe (g : Geometry a p) :
    ∀ ev ∈ leadPlan p a ++ middlePlan p a ++ tailPlan p a, Safe a p ev := by
  cases a
  · erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.inl (inside_offset g.code (d := 0) (w := 4) (by change 0 + 4 ≤ 96;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.spill⟩,
      ⟨.inl (inside_offset g.code (d := 4) (w := 4) (by change 4 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 8) (w := 4) (by change 8 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 12) (w := 4) (by change 12 + 4 ≤ 96;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 16 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 16) (w := 4) (by change 16 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 20) (w := 4) (by change 20 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inr ⟨.counter,inside_offset (g.stub .counter) (d := 0) (w := 4) (by change 0 + 4 ≤ 12;decide) (by decide)⟩,by simp⟩,
      ⟨.inr ⟨.counter,inside_offset (g.stub .counter) (d := 4) (w := 4) (by change 4 + 4 ≤ 12;decide) (by decide)⟩,by rw [List.forall_mem_singleton];exact .inr (.inl ⟨.counter,⟨Nat.le_refl _,Nat.le_refl _⟩⟩)⟩,
      ⟨.inr ⟨.counter,inside_offset (g.stub .counter) (d := 8) (w := 4) (by change 8 + 4 ≤ 12;decide) (by decide)⟩,by simp⟩,
      ⟨.inl (inside_offset g.code (d := 24) (w := 4) (by change 24 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 28) (w := 4) (by change 28 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inr ⟨.frequency,inside_offset (g.stub .frequency) (d := 0) (w := 4) (by change 0 + 4 ≤ 12;decide) (by decide)⟩,by simp⟩,
      ⟨.inr ⟨.frequency,inside_offset (g.stub .frequency) (d := 4) (w := 4) (by change 4 + 4 ≤ 12;decide) (by decide)⟩,by rw [List.forall_mem_singleton];exact .inr (.inl ⟨.frequency,⟨Nat.le_refl _,Nat.le_refl _⟩⟩)⟩,
      ⟨.inr ⟨.frequency,inside_offset (g.stub .frequency) (d := 8) (w := 4) (by change 8 + 4 ≤ 12;decide) (by decide)⟩,by simp⟩,
      ⟨.inl (inside_offset g.code (d := 32) (w := 4) (by change 32 + 4 ≤ 96;decide) (by decide)),by rw [List.forall_mem_singleton];left;simpa [plus] using g.room 0 8 (by decide) (by decide)⟩,
      ⟨.inl (inside_offset g.code (d := 36) (w := 4) (by change 36 + 4 ≤ 96;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 8 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 40) (w := 4) (by change 40 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 44) (w := 4) (by change 44 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 48) (w := 4) (by change 48 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 52) (w := 4) (by change 52 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 56) (w := 4) (by change 56 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 60) (w := 4) (by change 60 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 64) (w := 4) (by change 64 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 68) (w := 4) (by change 68 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 72) (w := 4) (by change 72 + 4 ≤ 96;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 16 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 76) (w := 4) (by change 76 + 4 ≤ 96;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,
      ⟨.inl (inside_offset g.code (d := 80) (w := 4) (by change 80 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 84) (w := 4) (by change 84 + 4 ≤ 96;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 88) (w := 4) (by change 88 + 4 ≤ 96;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.spill⟩,
      ⟨.inl (inside_offset g.code (d := 92) (w := 4) (by change 92 + 4 ≤ 96;decide) (by decide)),by simp⟩⟩
  · erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.inl (inside_offset g.code (d := 0) (w := 4) (by change 0 + 4 ≤ 52;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 4) (w := 5) (by change 4 + 5 ≤ 52;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 9) (w := 5) (by change 9 + 5 ≤ 52;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.callSlot⟩,
      ⟨.inr ⟨.counter,inside_offset (g.stub .counter) (d := 0) (w := 6) (by change 0 + 6 ≤ 6;decide) (by decide)⟩,by rw [List.forall_mem_singleton];exact .inr (.inl ⟨.counter,⟨Nat.le_refl _,Nat.le_refl _⟩⟩)⟩,
      ⟨.inl (inside_offset g.code (d := 14) (w := 5) (by change 14 + 5 ≤ 52;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 19) (w := 5) (by change 19 + 5 ≤ 52;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl g.callSlot⟩,
      ⟨.inr ⟨.frequency,inside_offset (g.stub .frequency) (d := 0) (w := 6) (by change 0 + 6 ≤ 6;decide) (by decide)⟩,by rw [List.forall_mem_singleton];exact .inr (.inl ⟨.frequency,⟨Nat.le_refl _,Nat.le_refl _⟩⟩)⟩,
      ⟨.inl (inside_offset g.code (d := 24) (w := 5) (by change 24 + 5 ≤ 52;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 32 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 29) (w := 5) (by change 29 + 5 ≤ 52;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 34) (w := 3) (by change 34 + 3 ≤ 52;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 37) (w := 5) (by change 37 + 5 ≤ 52;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inl (g.room 40 8 (by decide) (by decide))⟩,
      ⟨.inl (inside_offset g.code (d := 42) (w := 3) (by change 42 + 3 ≤ 52;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,
      ⟨.inl (inside_offset g.code (d := 45) (w := 2) (by change 45 + 2 ≤ 52;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 47) (w := 4) (by change 47 + 4 ≤ 52;decide) (by decide)),by simp⟩,
      ⟨.inl (inside_offset g.code (d := 51) (w := 1) (by change 51 + 1 ≤ 52;decide) (by decide)),by rw [List.forall_mem_singleton];exact .inr (.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩⟩

end Quic.ShellNow
