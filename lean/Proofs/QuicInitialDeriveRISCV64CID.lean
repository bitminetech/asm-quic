import Proofs.QuicInitialDeriveRISCV64Reload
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


theorem saltKept (e : Entry p base s perm)
    (d : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 416) (sep : 160 ≤ i)
    (h : Staged (rd p t) (view p t).byteAt (offset (stack s) 112) salt) :
    Staged (rd p u) (view p u).byteAt (offset (stack s) 112) salt := by
  apply h.keep
  · intro j hj
    change rd p u (atByte (atByte (stack s) 112) (8 * j)) = rd p t (atByte (atByte (stack s) 112) (8 * j))
    rw [plus]
    exact wordSame (k:=112+8 * j) e d hi (by omega) (by omega)
  · intro j hj
    change j < 20 at hj
    unfold offset
    change (view p u).byteAt (atByte (atByte (stack s) 112) (24+j)) = (view p t).byteAt (atByte (atByte (stack s) 112) (24+j))
    rw [plus]
    exact d.kept (floor e) hi (by omega) (by omega)

theorem afterStore {val : Address} (_pos : At p base s (store p t next (slot s i) 8 val) off)
    (e : Entry p base s perm) (hi : i < 52) :
    Delta (stack s) (8 * i) 8 (view p t).byteAt (view p (store p t next (slot s i) 8 val)).byteAt :=
  storeDelta e (slotGrant e hi) (by omega) (by omega)

def cidHeaderLog (base : Address) (s : RAMMachine) :=
  [touch base 132 true (slot s 22) 8,quiet base 134,touch base 138 true (slot s 20) 8,
   quiet base 140,touch base 142 true (slot s 21) 8]

theorem cidHeader (e : Entry p base s perm) (a132 : At p base s t 132) (h132 : Held p s t)
    (saltAt : Staged (rd p t) (view p t).byteAt (offset (stack s) 112) salt) :
    ∃ u, Path base t (cidHeaderLog base s) u ∧ At p base s u 144 ∧ Held p s u ∧
      Staged (rd p u) (view p u).byteAt (offset (stack s) 112) salt ∧
      Header (rd p u) (offset (stack s) 160) (count p s) := by
  obtain ⟨p132,a134⟩ := a132.store8 e h132.sp h132.arg (.inr (valid 2 (by decide)))
    (.inr (valid 19 (by decide))) 176 site132
    (show stack s + sign_extend (m:=64) (176 : BitVec 12) = slot s 22 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs132 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 132) 132 u = touch base 132 true (slot s 22) 8 := by
    rw [show slot s 22 = reg u .x2+176 by rw [reg2 sp];rfl];rfl
  rw [obs132 _ h132.sp] at p132
  have h134 := heldSlot a134 h132 e (by decide) (by decide)
  obtain ⟨p134,a138⟩ := a134.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 48 site134
  rw [show (0 : Address) + sign_extend (m:=64) (48 : BitVec 12) = 48 from BitVec.zero_add _] at p134 a138
  have h138 := heldSet a138 h134 (by decide)
  obtain ⟨p138,a140⟩ := a138.store8 e h138.sp (written a138 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 160 site138
    (show stack s + sign_extend (m:=64) (160 : BitVec 12) = slot s 20 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs138 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 138) 138 u = touch base 138 true (slot s 20) 8 := by
    rw [show slot s 20 = reg u .x2+160 by rw [reg2 sp];rfl];rfl
  rw [obs138 _ h138.sp] at p138
  have h140 := heldSlot a140 h138 e (by decide) (by decide)
  obtain ⟨p140,a142⟩ := a140.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site140
  rw [show (0 : Address) + sign_extend (m:=64) (24 : BitVec 12) = 24 from BitVec.zero_add _] at p140 a142
  have h142 := heldSet a142 h140 (by decide)
  obtain ⟨p142,a144⟩ := a142.store8 e h142.sp (written a142 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 168 site142
    (show stack s + sign_extend (m:=64) (168 : BitVec 12) = slot s 21 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs142 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 142) 142 u = touch base 142 true (slot s 21) 8 := by
    rw [show slot s 21 = reg u .x2+168 by rw [reg2 sp];rfl];rfl
  rw [obs142 _ h142.sp] at p142
  have h144 := heldSlot a144 h142 e (by decide) (by decide)
  refine ⟨_,p132.trans (p134.trans (p138.trans (p140.trans p142))),a144,h144,?_,?_,?_,?_⟩
  · have r1 := saltKept e (afterStore a134 e (by decide)) (by decide) (by decide) saltAt
    have r2 := saltKept e (afterStore a140 e (by decide)) (by decide) (by decide) r1
    exact saltKept e (afterStore a144 e (by decide)) (by decide) (by decide) r2
  · exact (slotOther e (by decide : 21 < 52) (by decide : 20 < 52) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 20 < 52)) 48)
  · rw [show atByte (offset (stack s) 160) 8 = slot s 21 from addOffset _ _ 8]
    exact storedWord e (slotGrant e (by decide : 21 < 52)) 24
  · rw [show atByte (offset (stack s) 160) 16 = slot s 22 from addOffset _ _ 16]
    exact (slotOther e (by decide : 21 < 52) (by decide : 22 < 52) (by decide)).trans
      ((slotOther e (by decide : 20 < 52) (by decide : 22 < 52) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 22 < 52)) (BitVec.ofNat 64 (count p s))))

end Quic.InitialDerive.RISCV64
