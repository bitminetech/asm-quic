import Proofs.QuicFinishedMacRISCV64Save
noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem heldSlot (_pos : At p base s (store p t next (slot s i) 8 v) off)
    (h : Held p s t) (e : Entry p base s perm) (lo : 13 ≤ i) (hi : i < 50) :
    Held p s (store p t next (slot s i) 8 v) := h.save e lo hi

def initLog (base : Address) (s : RAMMachine) :=
  saveLog base s ++ [quiet base 32,
    touch base 36 true (slot s 16) 8,
    quiet base 38,
    touch base 42 true (slot s 14) 8,
    quiet base 44,
    touch base 46 true (slot s 15) 8,
    touch base 48 true (slot s 23) 8,
    quiet base 50,
    touch base 54 true (slot s 21) 8,
    quiet base 56,
    touch base 58 true (slot s 22) 8]

theorem initHeaders (e : Entry p base s perm) :
    ∃ u, Path base s (initLog base s) u ∧ At p base s u 60 ∧ Held p s u ∧ Headers p s u := by
  obtain ⟨t,run,a32,h32⟩ := save e
  obtain ⟨p32,a36⟩ := a32.addi e (zero _) (.inl rfl) 6 (valid 6 (by decide)) 32 site32
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p32 a36
  have h36 := heldSet a36 h32 (by decide)
  obtain ⟨p36,a38⟩ := a36.store8 e h36.sp (written a36 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 6 (by decide))) 128 site36
    (show stack s + sign_extend (m:=64) (128 : BitVec 12) = slot s 16 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs36 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 36) 36 u = touch base 36 true (slot s 16) 8 := by
    rw [show slot s 16 = reg u .x2+128 by rw [reg2 sp];rfl];rfl
  rw [obs36 _ h36.sp] at p36
  have h38 := heldSlot a38 h36 e (by decide) (by decide)
  obtain ⟨p38,a42⟩ := a38.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 56 site38
  rw [show (0 : Address) + sign_extend (m:=64) (56 : BitVec 12) = 56 from BitVec.zero_add _] at p38 a42
  have h42 := heldSet a42 h38 (by decide)
  obtain ⟨p42,a44⟩ := a42.store8 e h42.sp (written a42 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 112 site42
    (show stack s + sign_extend (m:=64) (112 : BitVec 12) = slot s 14 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs42 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 42) 42 u = touch base 42 true (slot s 14) 8 := by
    rw [show slot s 14 = reg u .x2+112 by rw [reg2 sp];rfl];rfl
  rw [obs42 _ h42.sp] at p42
  have h44 := heldSlot a44 h42 e (by decide) (by decide)
  obtain ⟨p44,a46⟩ := a44.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site44
  rw [show (0 : Address) + sign_extend (m:=64) (24 : BitVec 12) = 24 from BitVec.zero_add _] at p44 a46
  have h46 := heldSet a46 h44 (by decide)
  obtain ⟨p46,a48⟩ := a46.store8 e h46.sp (written a46 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 120 site46
    (show stack s + sign_extend (m:=64) (120 : BitVec 12) = slot s 15 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs46 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 46) 46 u = touch base 46 true (slot s 15) 8 := by
    rw [show slot s 15 = reg u .x2+120 by rw [reg2 sp];rfl];rfl
  rw [obs46 _ h46.sp] at p46
  have h48 := heldSlot a48 h46 e (by decide) (by decide)
  obtain ⟨p48,a50⟩ := a48.store8 e h48.sp (carried a46 (carried a42 (written a36 (by decide)).stored (by decide)).stored (by decide)).stored (.inr (valid 2 (by decide)))
    (.inr (valid 6 (by decide))) 184 site48
    (show stack s + sign_extend (m:=64) (184 : BitVec 12) = slot s 23 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs48 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 48) 48 u = touch base 48 true (slot s 23) 8 := by
    rw [show slot s 23 = reg u .x2+184 by rw [reg2 sp];rfl];rfl
  rw [obs48 _ h48.sp] at p48
  have h50 := heldSlot a50 h48 e (by decide) (by decide)
  obtain ⟨p50,a54⟩ := a50.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 56 site50
  rw [show (0 : Address) + sign_extend (m:=64) (56 : BitVec 12) = 56 from BitVec.zero_add _] at p50 a54
  have h54 := heldSet a54 h50 (by decide)
  obtain ⟨p54,a56⟩ := a54.store8 e h54.sp (written a54 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 168 site54
    (show stack s + sign_extend (m:=64) (168 : BitVec 12) = slot s 21 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs54 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 54) 54 u = touch base 54 true (slot s 21) 8 := by
    rw [show slot s 21 = reg u .x2+168 by rw [reg2 sp];rfl];rfl
  rw [obs54 _ h54.sp] at p54
  have h56 := heldSlot a56 h54 e (by decide) (by decide)
  obtain ⟨p56,a58⟩ := a56.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site56
  rw [show (0 : Address) + sign_extend (m:=64) (24 : BitVec 12) = 24 from BitVec.zero_add _] at p56 a58
  have h58 := heldSet a58 h56 (by decide)
  obtain ⟨p58,a60⟩ := a58.store8 e h58.sp (written a58 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 176 site58
    (show stack s + sign_extend (m:=64) (176 : BitVec 12) = slot s 22 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs58 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 58) 58 u = touch base 58 true (slot s 22) 8 := by
    rw [show slot s 22 = reg u .x2+176 by rw [reg2 sp];rfl];rfl
  rw [obs58 _ h58.sp] at p58
  have h60 := heldSlot a60 h58 e (by decide) (by decide)
  refine ⟨_,run.trans (p32.trans (p36.trans (p38.trans (p42.trans (p44.trans (p46.trans (p48.trans (p50.trans (p54.trans (p56.trans (p58))))))))))),a60,h60,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (slotOther e (by decide : 22 < 50) (by decide : 14 < 50) (by decide)).trans
      ((slotOther e (by decide : 21 < 50) (by decide : 14 < 50) (by decide)).trans
      ((slotOther e (by decide : 23 < 50) (by decide : 14 < 50) (by decide)).trans
      ((slotOther e (by decide : 15 < 50) (by decide : 14 < 50) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 14 < 50)) 56))))
  · rw [show offset (stack s) 112+8 = slot s 15 from addOffset _ _ 8]
    exact (slotOther e (by decide : 22 < 50) (by decide : 15 < 50) (by decide)).trans
      ((slotOther e (by decide : 21 < 50) (by decide : 15 < 50) (by decide)).trans
      ((slotOther e (by decide : 23 < 50) (by decide : 15 < 50) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 15 < 50)) 24)))
  · rw [show offset (stack s) 112+16 = slot s 16 from addOffset _ _ 16]
    exact (slotOther e (by decide : 22 < 50) (by decide : 16 < 50) (by decide)).trans
      ((slotOther e (by decide : 21 < 50) (by decide : 16 < 50) (by decide)).trans
      ((slotOther e (by decide : 23 < 50) (by decide : 16 < 50) (by decide)).trans
      ((slotOther e (by decide : 15 < 50) (by decide : 16 < 50) (by decide)).trans
      ((slotOther e (by decide : 14 < 50) (by decide : 16 < 50) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 16 < 50)) 32)))))
  · exact (slotOther e (by decide : 22 < 50) (by decide : 21 < 50) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 21 < 50)) 56)
  · rw [show offset (stack s) 168+8 = slot s 22 from addOffset _ _ 8]
    exact storedWord e (slotGrant e (by decide : 22 < 50)) 24
  · rw [show offset (stack s) 168+16 = slot s 23 from addOffset _ _ 16]
    exact (slotOther e (by decide : 22 < 50) (by decide : 23 < 50) (by decide)).trans
      ((slotOther e (by decide : 21 < 50) (by decide : 23 < 50) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 23 < 50)) 32))

end Quic.FinishedMac.RISCV64
