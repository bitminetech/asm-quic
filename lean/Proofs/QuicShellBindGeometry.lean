import Expected.QuicShellBindPlan
import Proofs.QuicHeapAllocRegion

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)

variable {r : Routine} {a : Profile} {p : Key}

theorem sub_fit (v : Address) {d : Nat} (h : d ≤ v.toNat) :
    (v - BitVec.ofNat 64 d).toNat = v.toNat - d := by
  have eq : (BitVec.ofNat 64 d).toNat = d := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h v.isLt)
  rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 d).toNat ≤ v.toNat by rwa [eq]),eq]

theorem Geometry.frame_nat (g : Geometry r a p) :
    (p.frame r a).toNat = p.sp.toNat - frameSize r a :=
  sub_fit p.sp (by have := g.low; omega)

theorem Geometry.stack_nat (g : Geometry r a p) :
    (p.stack r a).base.toNat + (p.stack r a).size = p.sp.toNat := by
  have low := g.low
  have f := g.frame_nat
  change (p.frame r a - BitVec.ofNat 64 (p.reserve + a.stack)).toNat + _ = _
  rw [sub_fit _ (by omega)]
  simp only [Key.stack]
  omega

theorem Geometry.stackValid (g : Geometry r a p) : (p.stack r a).Valid := by
  unfold Region.Valid
  rw [g.stack_nat]
  exact Nat.le_of_lt p.sp.isLt

theorem Geometry.room (g : Geometry r a p) (d w : Nat)
    (fit : d + w ≤ frameSize r a) (pos : 0 < w) :
    inside (p.stack r a) (plus (p.frame r a) d) w := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame r a) (frameSize r a)).Valid := by
    change (p.frame r a).toNat + frameSize r a ≤ 2^64
    omega
  have eq : (plus (p.frame r a) d).toNat = (p.frame r a).toNat+d := offset_nat valid fit pos
  have len := g.stack_nat
  change _ + (p.reserve + a.stack + frameSize r a) = _ at len
  unfold inside
  rw [eq,g.stack_nat]
  omega


theorem Geometry.callSlot (g : Geometry r a p) (x : a.stack = 8) :
    inside (p.stack r a) (p.frame r a - 8) 8 := by
  have low := g.low
  have fn := g.frame_nat
  have eq := sub_fit (p.frame r a) (d := 8) (by omega)
  have len := g.stack_nat
  change _ + (p.reserve + a.stack + frameSize r a) = _ at len
  unfold inside
  rw [g.stack_nat]
  change (p.stack r a).base.toNat ≤ (p.frame r a - BitVec.ofNat 64 8).toNat ∧
    (p.frame r a - BitVec.ofNat 64 8).toNat + 8 ≤ _
  rw [eq]
  omega

def Operand.check (r : Routine) (a : Profile) (_p : Key) : Operand → Bool
  | .none => true
  | .frame _ d n => decide (d+n ≤ frameSize r a ∧ 0 < n)
  | .buffer _ d n => decide (d+n ≤ 176 ∧ 0 < n)
  | .request d n => decide (d+n ≤ 32 ∧ 0 < n)
  | .store d n => decide (d+n ≤ 40 ∧ 0 < n)
  | .pushReturn | .popReturn => decide (a.stack = 8)

theorem cpuSafe (g : Geometry r a p) {off n d}
    (pos : 0 < n) (fit : off+n ≤ (image r a).code.length)
    (valid : Operand.check r a p d = true) :
    (cpu r a p off n d).safe r a p := by
  refine ⟨.inl (inside_offset g.code fit pos),?_⟩
  change ∀ op ∈ Operand.data r a p d, _
  cases d <;> simp only [Operand.check,decide_eq_true_eq] at valid
  · simp [Operand.data]
  · rename_i rw delta width
    simp only [Operand.data,List.forall_mem_singleton]
    cases rw <;> exact .inl (g.room delta width valid.1 valid.2)
  · rename_i rw delta width
    have h := inside_offset g.buffer (d := delta) (w := width) valid.1 valid.2
    simp only [Operand.data,List.forall_mem_singleton]
    cases rw
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr h)
  · rename_i delta width
    simp only [Operand.data,List.forall_mem_singleton]
    exact .inr (.inr (.inr (.inr (.inl (inside_offset g.request (d := delta) (w := width) valid.1 valid.2)))))
  · rename_i delta width
    simp only [Operand.data,List.forall_mem_singleton]
    exact .inr (.inl (inside_offset g.part (d := delta) (w := width) valid.1 valid.2))
  · simp only [Operand.data,List.forall_mem_singleton]
    exact .inl (g.callSlot valid)
  · simp only [Operand.data,List.forall_mem_singleton]
    exact .inr (.inl ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_of_eq valid.symm) _⟩)

theorem trapSafe (g : Geometry r a p) {off n fd}
    (pos : 0 < n) (fit : off+n ≤ (image r a).code.length) :
    (trap p off n fd).safe r a p :=
  ⟨.inl (inside_offset g.code fit pos),by simp⟩

theorem bridgeSafe (g : Geometry r a p) {t off n load}
    (mem : t ∈ (image r a).imports) (pos : 0 < n) (fit : off+n ≤ t.code.length) :
    (bridge p t off n load).safe r a p := by
  refine ⟨.inr ⟨t,mem,inside_offset (g.imports t mem).1 fit pos⟩,?_⟩
  cases load
  · simp
  · simp only [if_true,List.forall_mem_singleton]
    exact .inr (.inr (.inr (.inr (.inr ⟨t,mem,Nat.le_refl _,Nat.le_refl _⟩))))

end Quic.ShellUDP.Bind
