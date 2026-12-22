import Proofs.QuicInitialDeriveRISCV64Hold
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within plus Delta)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem offsetPlus (a : Address) (i j : Nat) : offset (offset a i) j = offset a (i+j) :=
  addOffset a i j

theorem stackAt (s : RAMMachine) : atByte (bottom s) 1632 = stack s := by
  unfold bottom atByte stack; bv_omega

theorem narrow (e : Entry p base s perm) (hit : within (stack s) 416 a) :
    within (bottom s) 2048 a := by
  rw [within,stackNat e] at hit
  rw [within,bottomNat e]
  have := e.lower
  omega

theorem Pushed.same (h : Pushed p base s t 13) (e : Entry p base s perm)
    (a : Address) (away : ¬ within (stack s) 416 a) : (view p t).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply h.frame.2
  rintro ⟨j,hj,eq⟩
  have own : writes p s (p.physical (offset (stack s) j)).toNat := by
    refine .inl ⟨1632+j,by omega,?_⟩
    change (p.physical (atByte (bottom s) (1632+j))).toNat = _
    rw [← plus,stackAt];rfl
  have same := e.unique _ a own (BitVec.eq_of_toNat_eq eq)
  exact away (same ▸ (floor e).absolute hj)

def saveLog (base : Address) (s : RAMMachine) :=
  [quiet base 0] ++ (List.range 13).map (spillEvent base (stack s)) ++
    [quiet base 28,quiet base 30,touch base 32 false (cid s) 8]

theorem save (e : Entry p base s perm) :
    ∃ t, Path base s (saveLog base s) t ∧ At p base s t 36 ∧ Held p s t := by
  obtain ⟨a,run,h⟩ := pushAll (i:=13) e (by decide)
  obtain ⟨p28,b⟩ := h.pos.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 10 (by decide)))
    18 (valid 18 (by decide)) site28
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p28 b
  obtain ⟨p30,c⟩ := b.addReg e (zero _) (carried b h.cidPtr (by decide)) (.inl rfl)
    (.inr (valid 11 (by decide))) 9 (valid 9 (by decide)) site30
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p30 c
  have arg := written c (by decide)
  obtain ⟨p32,d⟩ := c.load8 e arg (.inr (valid 9 (by decide))) 19 (valid 19 (by decide))
    0 site32 (show cid s + sign_extend (m:=64) (0 : BitVec 12) = cid s from BitVec.add_zero _)
    (.inr ⟨rfl,rfl⟩) e.cidAligned
  have obs (u : RAMMachine) (r : HasWord u 9 (cid s)) :
      observe (offset base 32) 32 u = touch base 32 false (cid s) 8 := by
    change u.regs.get? .x9 = some (cid s) at r
    change (⟨_,_,[(.read,reg u .x9,8)]⟩ : Event) = _
    simp [touch,reg,r]
  rw [obs _ arg] at p32
  have same : mappedBytes (view p a) (cid s) 8 = BitVec.ofNat 64 (count p s) := by
    rw [count,BitVec.ofNat_toNat]
    apply mapped_agrees
    intro j hj
    exact h.same e _ (fun w => e.buffers.cid.away (show j < 32 by omega) (narrow e w))
  refine ⟨_,run.trans (p28.trans (p30.trans p32)),d,
    carried d (carried c (carried b h.sp (by decide)) (by decide)) (by decide),?_,
    carried d (carried c (written b (by decide)) (by decide)) (by decide),
    carried d arg (by decide),initializedSet (initializedSet (initializedSet h.init)),h.slots,h.same e⟩
  rw [← same]
  exact written d (by decide)

theorem wordSame (e : Entry p base s perm)
    (delta : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 416) (fit : k+8 ≤ 416) (sep : i+n ≤ k ∨ k+8 ≤ i) :
    rd p u (offset (stack s) k) = rd p t (offset (stack s) k) := by
  apply mapped_agrees
  intro j hj
  exact (show (view p u).byteAt (offset (offset (stack s) k) j) =
      (view p t).byteAt (offset (offset (stack s) k) j) by
    rw [offsetPlus]
    exact delta.kept (floor e) hi (by omega) (by omega))

end Quic.InitialDerive.RISCV64
