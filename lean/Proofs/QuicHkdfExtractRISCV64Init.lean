import Proofs.QuicHkdfExtractRISCV64Save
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


theorem heldSlot (_pos : At p base s (store p t next (slot s i) 8 v) off)
    (h : Held p s t) (e : Entry p base s perm) (lo : 13 ≤ i) (hi : i < 50) :
    Held p s (store p t next (slot s i) 8 v) := h.save e lo hi

def initLog (base : Address) (s : RAMMachine) :=
  saveLog base s ++ [quiet base 34,
    touch base 38 true (slot s 16) 8,
    quiet base 40,
    touch base 44 true (slot s 14) 8,
    quiet base 46,
    touch base 48 true (slot s 15) 8,
    touch base 50 true (slot s 23) 8,
    quiet base 52,
    touch base 56 true (slot s 21) 8,
    quiet base 58,
    touch base 60 true (slot s 22) 8]

theorem initHeaders (e : Entry p base s perm) :
    ∃ u, Path base s (initLog base s) u ∧ At p base s u 62 ∧ Held p s u ∧ Headers p s u := by
  obtain ⟨t,run,a34,h34⟩ := save e
  obtain ⟨p34,a38⟩ := a34.addi e (zero _) (.inl rfl) 6 (valid 6 (by decide)) 32 site34
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p34 a38
  have h38 := heldSet a38 h34 (by decide)
  obtain ⟨p38,a40⟩ := a38.store8 e h38.sp (written a38 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 6 (by decide))) 128 site38
    (show stack s + sign_extend (m:=64) (128 : BitVec 12) = slot s 16 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs38 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 38) 38 u = touch base 38 true (slot s 16) 8 := by
    rw [show slot s 16 = reg u .x2+128 by rw [reg2 sp];rfl];rfl
  rw [obs38 _ h38.sp] at p38
  have h40 := heldSlot a40 h38 e (by decide) (by decide)
  obtain ⟨p40,a44⟩ := a40.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 56 site40
  rw [show (0 : Address) + sign_extend (m:=64) (56 : BitVec 12) = 56 from BitVec.zero_add _] at p40 a44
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
  obtain ⟨p50,a52⟩ := a50.store8 e h50.sp (carried a48 (carried a44 (written a38 (by decide)).stored (by decide)).stored (by decide)).stored (.inr (valid 2 (by decide)))
    (.inr (valid 6 (by decide))) 184 site50
    (show stack s + sign_extend (m:=64) (184 : BitVec 12) = slot s 23 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs50 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 50) 50 u = touch base 50 true (slot s 23) 8 := by
    rw [show slot s 23 = reg u .x2+184 by rw [reg2 sp];rfl];rfl
  rw [obs50 _ h50.sp] at p50
  have h52 := heldSlot a52 h50 e (by decide) (by decide)
  obtain ⟨p52,a56⟩ := a52.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 56 site52
  rw [show (0 : Address) + sign_extend (m:=64) (56 : BitVec 12) = 56 from BitVec.zero_add _] at p52 a56
  have h56 := heldSet a56 h52 (by decide)
  obtain ⟨p56,a58⟩ := a56.store8 e h56.sp (written a56 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 168 site56
    (show stack s + sign_extend (m:=64) (168 : BitVec 12) = slot s 21 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs56 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 56) 56 u = touch base 56 true (slot s 21) 8 := by
    rw [show slot s 21 = reg u .x2+168 by rw [reg2 sp];rfl];rfl
  rw [obs56 _ h56.sp] at p56
  have h58 := heldSlot a58 h56 e (by decide) (by decide)
  obtain ⟨p58,a60⟩ := a58.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site58
  rw [show (0 : Address) + sign_extend (m:=64) (24 : BitVec 12) = 24 from BitVec.zero_add _] at p58 a60
  have h60 := heldSet a60 h58 (by decide)
  obtain ⟨p60,a62⟩ := a60.store8 e h60.sp (written a60 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 176 site60
    (show stack s + sign_extend (m:=64) (176 : BitVec 12) = slot s 22 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs60 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 60) 60 u = touch base 60 true (slot s 22) 8 := by
    rw [show slot s 22 = reg u .x2+176 by rw [reg2 sp];rfl];rfl
  rw [obs60 _ h60.sp] at p60
  have h62 := heldSlot a62 h60 e (by decide) (by decide)
  refine ⟨_,run.trans (p34.trans (p38.trans (p40.trans (p44.trans (p46.trans (p48.trans (p50.trans (p52.trans (p56.trans (p58.trans (p60))))))))))),a62,h62,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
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

end Quic.HkdfExtract.RISCV64
