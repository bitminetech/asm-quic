import Proofs.QuicShellClose
import Expected.QuicShellClosePlan
import Proofs.QuicHeapAllocRegion

namespace Quic.ShellClose
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)

variable {a : Profile} {p : Key}

theorem sub_fit (v : Address) {d : Nat} (h : d ≤ v.toNat) :
    (v - BitVec.ofNat 64 d).toNat = v.toNat - d := by
  have eq : (BitVec.ofNat 64 d).toNat = d := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h v.isLt)
  rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 d).toNat ≤ v.toNat by rwa [eq]),eq]

theorem Geometry.frame_nat (g : Geometry a p) :
    (p.frame a).toNat = p.sp.toNat - frameSize a :=
  sub_fit p.sp (by have := g.low; omega)

theorem Geometry.stack_nat (g : Geometry a p) :
    (p.stack a).base.toNat + (p.stack a).size = p.sp.toNat := by
  have low := g.low
  have f := g.frame_nat
  change (p.frame a - BitVec.ofNat 64 (p.reserve + a.stack)).toNat + _ = _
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
  change _ + (p.reserve + a.stack + frameSize a) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega


theorem Geometry.callSlot (g : Geometry a p) (x : a.stack = 8) :
    inside (p.stack a) (p.frame a - 8) 8 := by
  have low := g.low
  have fn := g.frame_nat
  have eq := sub_fit (p.frame a) (d := 8) (by omega)
  have len := g.stack_nat
  change _ + (p.reserve + a.stack + frameSize a) = _ at len
  unfold inside
  rw [g.stack_nat]
  change (p.stack a).base.toNat ≤ (p.frame a - BitVec.ofNat 64 8).toNat ∧
    (p.frame a - BitVec.ofNat 64 8).toNat + 8 ≤ _
  rw [eq]
  omega

def Operand.check (a : Profile) : Operand → Bool
  | .none => true
  | .frame _ d n => decide (d+n ≤ frameSize a ∧ 0 < n)
  | .count _ n => decide (n ≤ 8 ∧ 0 < n)
  | .slot _ d n => decide (d+n ≤ 40 ∧ 0 < n)
  | .pushReturn | .popReturn => decide (a.stack = 8)

theorem Geometry.cpuSafe (g : Geometry a p) {i off n d} (bound : i < 4)
    (pos : 0 < n) (fit : off+n ≤ (image a).code.length) (valid : Operand.check a d = true) :
    (cpu a p i off n d).safe a p := by
  refine ⟨.inl (inside_offset g.code fit pos),?_⟩
  change ∀ op ∈ Operand.data a p i d, _
  have room := g.extent
  cases d <;> simp only [Operand.check,decide_eq_true_eq] at valid
  · simp [Operand.data]
  · rename_i rw delta width
    simp only [Operand.data,List.forall_mem_singleton]
    cases rw <;> exact .inl (g.room delta width valid.1 valid.2)
  · rename_i rw width
    have h := inside_offset g.context (d := 8) (w := width)
      (by change 8 + width ≤ p.extent; omega) valid.2
    simp only [Operand.data,List.forall_mem_singleton]
    cases rw
    · exact .inr (.inr (.inl h))
    · exact .inr h
  · rename_i rw delta width
    have h := inside_offset g.context (d := 16+40*i+delta) (w := width)
      (by change 16+40*i+delta+width ≤ p.extent; omega) valid.2
    simp only [Operand.data,List.forall_mem_singleton]
    cases rw
    · exact .inr (.inr (.inl h))
    · exact .inr h
  · simp only [Operand.data,List.forall_mem_singleton]
    exact .inl (g.callSlot valid)
  · simp only [Operand.data,List.forall_mem_singleton]
    exact .inr (.inl ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_of_eq valid.symm) _⟩)

theorem Geometry.trapSafe (g : Geometry a p) {off n fd}
    (pos : 0 < n) (fit : off+n ≤ (image a).code.length) :
    (trap p off n fd).safe a p :=
  ⟨.inl (inside_offset g.code fit pos),by simp⟩

theorem Geometry.bridgeSafe (g : Geometry a p) {t off n load}
    (mem : t ∈ (image a).imports) (pos : 0 < n) (fit : off+n ≤ t.code.length) :
    (bridge p t off n load).safe a p := by
  refine ⟨.inr ⟨t,mem,inside_offset (g.imports t mem).1 fit pos⟩,?_⟩
  cases load
  · simp
  · simp only [if_true,List.forall_mem_singleton]
    exact .inr (.inr (.inr ⟨t,mem,Nat.le_refl _,Nat.le_refl _⟩))

end Quic.ShellClose
