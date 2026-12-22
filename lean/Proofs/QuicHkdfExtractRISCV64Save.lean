import Proofs.QuicHkdfExtractRISCV64Live
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem stackAt (s : RAMMachine) : atByte (bottom s) 912 = stack s := by
  unfold bottom atByte stack; bv_omega

theorem narrow (e : Entry p base s perm) (hit : within (stack s) 400 a) :
    within (bottom s) 1312 a := by
  rw [within,stackNat e] at hit
  rw [within,bottomNat e]
  have := e.lower
  omega

theorem Pushed.same (h : Pushed p base s t 13) (e : Entry p base s perm)
    (a : Address) (away : ¬ within (stack s) 400 a) : (view p t).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply h.frame.2
  rintro ⟨j,hj,eq⟩
  have own : writes p s (p.physical (offset (stack s) j)).toNat := by
    refine .inl ⟨912+j,by omega,?_⟩
    change (p.physical (atByte (bottom s) (912+j))).toNat = _
    rw [← plus,stackAt];rfl
  have same := e.unique _ a own (BitVec.eq_of_toNat_eq eq)
  exact away (same ▸ (floor e).absolute hj)

def saveLog (base : Address) (s : RAMMachine) :=
  [quiet base 0] ++ (List.range 13).map (spillEvent base (stack s)) ++
    [quiet base 28,quiet base 30,quiet base 32]

theorem save (e : Entry p base s perm) :
    ∃ t, Path base s (saveLog base s) t ∧ At p base s t 34 ∧ Held p s t := by
  obtain ⟨a,run,h⟩ := pushAll (i:=13) e (by decide)
  obtain ⟨p28,b⟩ := h.pos.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 10 (by decide)))
    9 (valid 9 (by decide)) site28
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p28 b
  obtain ⟨p30,c⟩ := b.addReg e (zero _) (carried b h.ikm (by decide)) (.inl rfl)
    (.inr (valid 11 (by decide))) 18 (valid 18 (by decide)) site30
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p30 c
  obtain ⟨p32,d⟩ := c.addReg e (zero _) (carried c (carried b h.dst (by decide)) (by decide))
    (.inl rfl) (.inr (valid 12 (by decide))) 19 (valid 19 (by decide)) site32
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p32 d
  exact ⟨_,run.trans (p28.trans (p30.trans p32)),d,
    carried d (carried c (carried b h.sp (by decide)) (by decide)) (by decide),
    carried d (carried c (written b (by decide)) (by decide)) (by decide),
    carried d (written c (by decide)) (by decide),written d (by decide),
    initializedSet (initializedSet (initializedSet h.init)),h.slots,h.same e⟩

structure Headers (p : Placement) (s t : RAMMachine) : Prop where
  salt : Header (rd p t) (offset (stack s) 112)
  ikm : Header (rd p t) (offset (stack s) 168)

theorem wordSame (e : Entry p base s perm)
    (delta : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 400) (fit : k+8 ≤ 400) (sep : i+n ≤ k ∨ k+8 ≤ i) :
    rd p u (offset (stack s) k) = rd p t (offset (stack s) k) := by
  apply mapped_agrees
  intro j hj
  exact (show (view p u).byteAt (offset (offset (stack s) k) j) =
      (view p t).byteAt (offset (offset (stack s) k) j) by
    rw [offsetPlus]
    exact delta.kept (floor e) hi (by omega) (by omega))

theorem Headers.keep (h : Headers p s t) (e : Entry p base s perm)
    (d : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 400) (first : i+n ≤ 112 ∨ 136 ≤ i) (second : i+n ≤ 168 ∨ 192 ≤ i) :
    Headers p s u := by
  have retain (k : Nat) (fit : k+24 ≤ 400) (sep : i+n ≤ k ∨ k+24 ≤ i)
      (hd : Header (rd p t) (offset (stack s) k)) : Header (rd p u) (offset (stack s) k) := by
    apply hd.keep
    intro q hq
    change rd p u (offset (offset (stack s) k) (8*q)) = rd p t (offset (offset (stack s) k) (8*q))
    rw [offsetPlus]
    exact wordSame e d hi (by omega) (by omega)
  exact ⟨retain 112 (by decide) first h.salt,retain 168 (by decide) second h.ikm⟩

end Quic.HkdfExtract.RISCV64
