import Proofs.QuicInitialDeriveRISCV64Dispatch
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem stayed {d : BitVec (8*n)} (_a : At p base s (store p t next a n d) off)
    (h : HasWord t k v) : HasWord (store p t next a n d) k v := h.stored

structure Setup (p : Placement) (base : Address) (s t : RAMMachine) (src : Address) (off k n : Nat) : Prop where
  pos : At p base s t off
  held : Held p s t
  dest : HasWord t 10 (offset (stack s) k)
  source : HasWord t 11 src
  amount : HasWord t 12 (BitVec.ofNat 64 n)

def saltCountLog (base : Address) (s : RAMMachine) :=
  [touch base 62 true (slot s 50) 8,quiet base 64,touch base 66 true (slot s 51) 8]

theorem Setup.saltCount (r : Setup p base s t src 62 k n) (e : Entry p base s perm) :
    ∃ u, Path base t (saltCountLog base s) u ∧ Counted p base s u src 68 k n ∧
      Delta (stack s) 400 16 (view p t).byteAt (view p u).byteAt := by
  obtain ⟨a62,h62,dest,source0,amount⟩ := r
  obtain ⟨p62,a64⟩ := a62.store8 e h62.sp (amount) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 400 site62 (d:=slot s 50) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs62 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 62) 62 u = touch base 62 true (slot s 50) 8 := by
    rw [show slot s 50 = reg u .x2+400 by rw [reg2 sp];rfl];rfl
  rw [obs62 _ h62.sp] at p62
  have h64 := heldSlot a64 h62 e (by decide) (by decide)
  have d := stayed a64 dest
  have source := stayed a64 source0
  obtain ⟨p64,a66⟩ := a64.addReg e (stayed a64 (amount)) d
    (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site64
  have h66 := heldSet a66 h64 (by decide)
  obtain ⟨p66,a68⟩ := a66.store8 e h66.sp (written a66 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 408 site66 (d:=slot s 51) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs66 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 66) 66 u = touch base 66 true (slot s 51) 8 := by
    rw [show slot s 51 = reg u .x2+408 by rw [reg2 sp];rfl];rfl
  rw [obs66 _ h66.sp] at p66
  have h68 := heldSlot a68 h66 e (by decide) (by decide)
  refine ⟨_,p62.trans (p64.trans p66),⟨a68,h68,stayed a68 (carried a66 d (by decide)),
    stayed a68 (carried a66 source (by decide)),?_⟩,?_⟩
  · exact (slotOther e (by decide : 51 < 52) (by decide : 50 < 52) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 50 < 52)) _)
  · intro a off
    have far (j : Nat) (hj : j = 50 ∨ j = 51) : ∀ i < 8, a ≠ offset (slot s j) i := by
      intro i hi eq
      apply off
      rw [eq,slot,offsetPlus]
      change Quic.HkdfExtract.within (atByte (stack s) 400) 16 (atByte (stack s) (8 * j + i))
      rw [within,(floor e).index (by decide),(floor e).index (by omega)]
      omega
    exact (outside e (slotGrant e (by decide : 51 < 52)) _ (far 51 (.inr rfl))).trans
      (outside e (slotGrant e (by decide : 50 < 52)) _ (far 50 (.inl rfl)))

def cidCountLog (base : Address) (s : RAMMachine) :=
  [touch base 152 true (slot s 50) 8,quiet base 154,touch base 156 true (slot s 51) 8]

theorem Setup.cidCount (r : Setup p base s t src 152 k n) (e : Entry p base s perm) :
    ∃ u, Path base t (cidCountLog base s) u ∧ Counted p base s u src 158 k n ∧
      Delta (stack s) 400 16 (view p t).byteAt (view p u).byteAt := by
  obtain ⟨a152,h152,dest,source0,amount⟩ := r
  obtain ⟨p152,a154⟩ := a152.store8 e h152.sp (amount) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 400 site152 (d:=slot s 50) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs152 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 152) 152 u = touch base 152 true (slot s 50) 8 := by
    rw [show slot s 50 = reg u .x2+400 by rw [reg2 sp];rfl];rfl
  rw [obs152 _ h152.sp] at p152
  have h154 := heldSlot a154 h152 e (by decide) (by decide)
  have d := stayed a154 dest
  have source := stayed a154 source0
  obtain ⟨p154,a156⟩ := a154.addReg e (stayed a154 (amount)) d
    (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site154
  have h156 := heldSet a156 h154 (by decide)
  obtain ⟨p156,a158⟩ := a156.store8 e h156.sp (written a156 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 408 site156 (d:=slot s 51) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs156 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 156) 156 u = touch base 156 true (slot s 51) 8 := by
    rw [show slot s 51 = reg u .x2+408 by rw [reg2 sp];rfl];rfl
  rw [obs156 _ h156.sp] at p156
  have h158 := heldSlot a158 h156 e (by decide) (by decide)
  refine ⟨_,p152.trans (p154.trans p156),⟨a158,h158,stayed a158 (carried a156 d (by decide)),
    stayed a158 (carried a156 source (by decide)),?_⟩,?_⟩
  · exact (slotOther e (by decide : 51 < 52) (by decide : 50 < 52) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 50 < 52)) _)
  · intro a off
    have far (j : Nat) (hj : j = 50 ∨ j = 51) : ∀ i < 8, a ≠ offset (slot s j) i := by
      intro i hi eq
      apply off
      rw [eq,slot,offsetPlus]
      change Quic.HkdfExtract.within (atByte (stack s) 400) 16 (atByte (stack s) (8 * j + i))
      rw [within,(floor e).index (by decide),(floor e).index (by omega)]
      omega
    exact (outside e (slotGrant e (by decide : 51 < 52)) _ (far 51 (.inr rfl))).trans
      (outside e (slotGrant e (by decide : 50 < 52)) _ (far 50 (.inl rfl)))

end Quic.InitialDerive.RISCV64
