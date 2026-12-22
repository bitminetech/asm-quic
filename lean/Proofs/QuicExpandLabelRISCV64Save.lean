import Proofs.QuicExpandLabelRISCV64Live
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}


theorem stackAt (s : RAMMachine) : atByte (bottom s) 928 = stack s := by
  unfold bottom atByte stack; bv_omega

theorem narrow (e : Entry p base s perm) (hit : within (stack s) 592 a) :
    within (bottom s) 1520 a := by
  rw [within,stackNat e] at hit
  rw [within,bottomNat e]
  have := e.lower
  omega

theorem Pushed.same (h : Pushed p base s t 13) (e : Entry p base s perm)
    (a : Address) (away : ¬ within (stack s) 592 a) : (view p t).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply h.frame.2
  rintro ⟨j,hj,eq⟩
  have own : writes p s (p.physical (offset (stack s) j)).toNat := by
    refine .inl ⟨928+j,by omega,?_⟩
    change (p.physical (atByte (bottom s) (928+j))).toNat = _
    rw [← plus,stackAt];rfl
  have same := e.unique _ a own (BitVec.eq_of_toNat_eq eq)
  exact away (same ▸ (floor e).absolute hj)

def saveLog (base : Address) (s : RAMMachine) :=
  [quiet base 0] ++ (List.range 13).map (spillEvent base (stack s)) ++
    [quiet base 30,quiet base 32,quiet base 34,quiet base 36,quiet base 38,quiet base 40,quiet base 42]

def Local (p : Placement) (s t : RAMMachine) :=
  ∀ a, ¬ within (stack s) 592 a → (view p t).byteAt a = (view p s).byteAt a

theorem save (e : Entry p base s perm) :
    ∃ t, Path base s (saveLog base s) t ∧ At p base s t 44 ∧
      Held (snapshot s 9) p s t ∧ Local p s t := by
  obtain ⟨a,run,h⟩ := pushAll (i:=13) e (by decide)
  have a30 := h.pos
  have aux : HasWord a 24 (snapshot s 9) := h.regs 9 (by decide)
  obtain ⟨p30,a32⟩ := a30.addReg e (zero _) (h.secret) (.inl rfl)
    (.inr (valid 10 (by decide))) 9 (valid 9 (by decide)) site30
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p30 a32
  obtain ⟨p32,a34⟩ := a32.addReg e (zero _) (carried a32 (h.label) (by decide)) (.inl rfl)
    (.inr (valid 11 (by decide))) 18 (valid 18 (by decide)) site32
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p32 a34
  obtain ⟨p34,a36⟩ := a34.addReg e (zero _) (carried a34 (carried a32 (h.labelLen) (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 12 (by decide))) 19 (valid 19 (by decide)) site34
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p34 a36
  obtain ⟨p36,a38⟩ := a36.addReg e (zero _) (carried a36 (carried a34 (carried a32 (h.context) (by decide)) (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 13 (by decide))) 20 (valid 20 (by decide)) site36
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p36 a38
  obtain ⟨p38,a40⟩ := a38.addReg e (zero _) (carried a38 (carried a36 (carried a34 (carried a32 (h.contextLen) (by decide)) (by decide)) (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 14 (by decide))) 21 (valid 21 (by decide)) site38
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p38 a40
  obtain ⟨p40,a42⟩ := a40.addReg e (zero _) (carried a40 (carried a38 (carried a36 (carried a34 (carried a32 (h.length) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 15 (by decide))) 22 (valid 22 (by decide)) site40
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p40 a42
  obtain ⟨p42,a44⟩ := a42.addReg e (zero _) (carried a42 (carried a40 (carried a38 (carried a36 (carried a34 (carried a32 (h.dst) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 16 (by decide))) 23 (valid 23 (by decide)) site42
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p42 a44
  exact ⟨_,run.trans (p30.trans (p32.trans (p34.trans (p36.trans (p38.trans (p40.trans (p42))))))),a44,
    ⟨carried a44 (carried a42 (carried a40 (carried a38 (carried a36 (carried a34 (carried a32 (h.sp) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a44 (carried a42 (carried a40 (carried a38 (carried a36 (carried a34 (written a32 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a44 (carried a42 (carried a40 (carried a38 (carried a36 (written a34 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a44 (carried a42 (carried a40 (carried a38 (written a36 (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a44 (carried a42 (carried a40 (written a38 (by decide)) (by decide)) (by decide)) (by decide),
    carried a44 (carried a42 (written a40 (by decide)) (by decide)) (by decide),
    carried a44 (written a42 (by decide)) (by decide),
    written a44 (by decide),
    carried a44 (carried a42 (carried a40 (carried a38 (carried a36 (carried a34 (carried a32 (aux) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (h.init))))))),h.slots⟩,h.same e⟩

theorem wordSame (e : Entry p base s perm)
    (delta : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 592) (fit : k+8 ≤ 592) (sep : i+n ≤ k ∨ k+8 ≤ i) :
    rd p u (offset (stack s) k) = rd p t (offset (stack s) k) := by
  apply mapped_agrees
  intro j hj
  exact (show (view p u).byteAt (offset (offset (stack s) k) j) =
      (view p t).byteAt (offset (offset (stack s) k) j) by
    rw [offsetPlus]
    exact delta.kept (floor e) hi (by omega) (by omega))

end Quic.ExpandLabel.RISCV64
