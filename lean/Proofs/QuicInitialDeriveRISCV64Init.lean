import Proofs.QuicInitialDeriveRISCV64Save
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem heldSlot (_pos : At p base s (store p t next (slot s i) 8 v) off)
    (h : Held p s t) (e : Entry p base s perm) (lo : 13 ≤ i) (hi : i < 52) :
    Held p s (store p t next (slot s i) 8 v) := h.save e lo hi

def initLog (base : Address) (s : RAMMachine) :=
  saveLog base s ++ [quiet base 36,touch base 38 true (slot s 16) 8,
    quiet base 40,touch base 44 true (slot s 14) 8,
    quiet base 46,touch base 48 true (slot s 15) 8]

theorem initSalt (e : Entry p base s perm) :
    ∃ u, Path base s (initLog base s) u ∧ At p base s u 50 ∧ Held p s u ∧
      Header (rd p u) (offset (stack s) 112) 20 := by
  obtain ⟨t,run,a36,h36⟩ := save e
  obtain ⟨p36,a38⟩ := a36.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 20 site36
  rw [show (0 : Address) + sign_extend (m:=64) (20 : BitVec 12) = 20 from BitVec.zero_add _] at p36 a38
  have h38 := heldSet a38 h36 (by decide)
  obtain ⟨p38,a40⟩ := a38.store8 e h38.sp (written a38 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 128 site38
    (show stack s + sign_extend (m:=64) (128 : BitVec 12) = slot s 16 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs38 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 38) 38 u = touch base 38 true (slot s 16) 8 := by
    rw [show slot s 16 = reg u .x2+128 by rw [reg2 sp];rfl];rfl
  rw [obs38 _ h38.sp] at p38
  have h40 := heldSlot a40 h38 e (by decide) (by decide)
  obtain ⟨p40,a44⟩ := a40.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 48 site40
  rw [show (0 : Address) + sign_extend (m:=64) (48 : BitVec 12) = 48 from BitVec.zero_add _] at p40 a44
  have h44 := heldSet a44 h40 (by decide)
  obtain ⟨p44,a46⟩ := a44.store8 e h44.sp (written a44 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 112 site44
    (show stack s + sign_extend (m:=64) (112 : BitVec 12) = slot s 14 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs44 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 44) 44 u = touch base 44 true (slot s 14) 8 := by
    rw [show slot s 14 = reg u .x2+112 by rw [reg2 sp];rfl];rfl
  rw [obs44 _ h44.sp] at p44
  have h46 := heldSlot a46 h44 e (by decide) (by decide)
  obtain ⟨p46,a48⟩ := a46.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site46
  rw [show (0 : Address) + sign_extend (m:=64) (24 : BitVec 12) = 24 from BitVec.zero_add _] at p46 a48
  have h48 := heldSet a48 h46 (by decide)
  obtain ⟨p48,a50⟩ := a48.store8 e h48.sp (written a48 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 120 site48
    (show stack s + sign_extend (m:=64) (120 : BitVec 12) = slot s 15 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs48 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 48) 48 u = touch base 48 true (slot s 15) 8 := by
    rw [show slot s 15 = reg u .x2+120 by rw [reg2 sp];rfl];rfl
  rw [obs48 _ h48.sp] at p48
  have h50 := heldSlot a50 h48 e (by decide) (by decide)
  refine ⟨_,run.trans (p36.trans (p38.trans (p40.trans (p44.trans (p46.trans p48))))),a50,h50,?_,?_,?_⟩
  · exact (slotOther e (by decide : 15 < 52) (by decide : 14 < 52) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 14 < 52)) 48)
  · rw [show atByte (offset (stack s) 112) 8 = slot s 15 from addOffset _ _ 8]
    exact storedWord e (slotGrant e (by decide : 15 < 52)) 24
  · rw [show atByte (offset (stack s) 112) 16 = slot s 16 from addOffset _ _ 16]
    exact (slotOther e (by decide : 15 < 52) (by decide : 16 < 52) (by decide)).trans
      ((slotOther e (by decide : 14 < 52) (by decide : 16 < 52) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 16 < 52)) 20))

#print axioms initSalt
end Quic.InitialDerive.RISCV64
