import Proofs.QuicExpandLabelRISCV64Route
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}


open Quic.HkdfExtract (Header)

theorem heldSlot (_pos : At p base s (store p t next (slot s i) 8 v) off)
    (h : Held tag p s t) (e : Entry p base s perm) (lo : 13 ≤ i) (hi : i < 74) :
    Held tag p s (store p t next (slot s i) 8 v) := h.save e lo hi

theorem Local.extend (h : Local p s t) (e : Entry p base s perm)
    (d : Delta (stack s) i n (view p t).byteAt (view p u).byteAt) (hi : i+n ≤ 592) (lo : i < 592) :
    Local p s u :=
  fun a off => (d.outside (floor e) hi lo off).trans (h a off)

def initLog (base : Address) (s : RAMMachine) :=
  saveLog base s ++ [quiet base 44,
   touch base 48 true (slot s 16) 8,
   quiet base 50,
   touch base 54 true (slot s 14) 8,
   quiet base 56,
   touch base 58 true (slot s 15) 8,
   quiet base 60,
   quiet base 62,
   quiet base 64]

theorem initHeader (e : Entry p base s perm) :
    ∃ u, Path base s (initLog base s) u ∧
      CopyArgs (snapshot s 9) p base (pointers s).secret s u 68 136 32 ∧
      Local p s u ∧ Header (rd p u) (offset (stack s) 112) := by
  obtain ⟨t,run,a44,h44,f⟩ := save e
  obtain ⟨p44,a48⟩ := a44.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 32 site44
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p44 a48
  have h48 := heldSet a48 h44 (by decide)
  obtain ⟨p48,a50⟩ := a48.store8 e h48.sp (written a48 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 128 site48
    (show stack s + sign_extend (m:=64) (128 : BitVec 12) = slot s 16 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs48 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 48) 48 u = touch base 48 true (slot s 16) 8 := by
    rw [show slot s 16 = reg u .x2+128 by rw [reg2 sp];rfl];rfl
  rw [obs48 _ h48.sp] at p48
  have d50 := slotDelta (i:=16) e (by decide) a50
  have h50 := heldSlot a50 h48 e (by decide) (by decide)
  obtain ⟨p50,a54⟩ := a50.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 56 site50
  rw [show (0 : Address) + sign_extend (m:=64) (56 : BitVec 12) = 56 from BitVec.zero_add _] at p50 a54
  have h54 := heldSet a54 h50 (by decide)
  obtain ⟨p54,a56⟩ := a54.store8 e h54.sp (written a54 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 112 site54
    (show stack s + sign_extend (m:=64) (112 : BitVec 12) = slot s 14 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs54 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 54) 54 u = touch base 54 true (slot s 14) 8 := by
    rw [show slot s 14 = reg u .x2+112 by rw [reg2 sp];rfl];rfl
  rw [obs54 _ h54.sp] at p54
  have d56 := slotDelta (i:=14) e (by decide) a56
  have h56 := heldSlot a56 h54 e (by decide) (by decide)
  obtain ⟨p56,a58⟩ := a56.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site56
  rw [show (0 : Address) + sign_extend (m:=64) (24 : BitVec 12) = 24 from BitVec.zero_add _] at p56 a58
  have h58 := heldSet a58 h56 (by decide)
  obtain ⟨p58,a60⟩ := a58.store8 e h58.sp (written a58 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 120 site58
    (show stack s + sign_extend (m:=64) (120 : BitVec 12) = slot s 15 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs58 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 58) 58 u = touch base 58 true (slot s 15) 8 := by
    rw [show slot s 15 = reg u .x2+120 by rw [reg2 sp];rfl];rfl
  rw [obs58 _ h58.sp] at p58
  have d60 := slotDelta (i:=15) e (by decide) a60
  have h60 := heldSlot a60 h58 e (by decide) (by decide)
  obtain ⟨p60,a62⟩ := a60.addi e h60.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 136 site60
  rw [show stack s + sign_extend (m:=64) (136 : BitVec 12) = offset (stack s) 136 from rfl] at p60 a62
  have h62 := heldSet a62 h60 (by decide)
  obtain ⟨p62,a64⟩ := a62.addReg e (zero _) h62.secret (.inl rfl) (.inr (valid 9 (by decide))) 11 (valid 11 (by decide)) site62
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p62 a64
  have h64 := heldSet a64 h62 (by decide)
  obtain ⟨p64,a68⟩ := a64.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 32 site64
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p64 a68
  have h68 := heldSet a68 h64 (by decide)
  have f50 := f.extend e d50 (by decide) (by decide)
  have f56 := f50.extend e d56 (by decide) (by decide)
  have f60 := f56.extend e d60 (by decide) (by decide)
  refine ⟨_,run.trans (p44.trans (p48.trans (p50.trans (p54.trans (p56.trans (p58.trans (p60.trans (p62.trans (p64))))))))),⟨a68,h68,
    carried a68 (carried a64 (written a62 (by decide)) (by decide)) (by decide),carried a68 (written a64 (by decide)) (by decide),written a68 (by decide)⟩,f60,?_,?_,?_⟩
  · exact (slotOther e (by decide : 15 < 74) (by decide : 14 < 74) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 14 < 74)) 56)
  · rw [show offset (stack s) 112+8 = slot s 15 from addOffset _ _ 8]
    exact storedWord e (slotGrant e (by decide : 15 < 74)) 24
  · rw [show offset (stack s) 112+16 = slot s 16 from addOffset _ _ 16]
    exact (slotOther e (by decide : 15 < 74) (by decide : 16 < 74) (by decide)).trans
      ((slotOther e (by decide : 14 < 74) (by decide : 16 < 74) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 16 < 74)) 32))

end Quic.ExpandLabel.RISCV64
