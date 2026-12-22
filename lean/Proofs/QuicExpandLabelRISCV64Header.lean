import Proofs.QuicExpandLabelRISCV64Pack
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


def headerLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 392,touch base 396 true (slot s 23) 8,
   quiet base 398,
   touch base 402 true (slot s 21) 8,
   quiet base 404,
   touch base 406 true (slot s 22) 8,
   touch base 408 true (slot s 34) 8,
   quiet base 410,
   touch base 414 true (slot s 35) 8,
   quiet base 416,
   touch base 420 true (slot s 61) 8]

theorem headerPath (e : Entry p base s perm) (a392 : At p base s t 392)
    (h : Part p s t (infoLen s) (encode (parameters p s)))
    (last : HasWord t 10 (offset (stack s) (192+ infoLen s))) :
    ∃ u, Path base t (headerLog base s) u ∧ At p base s u 422 ∧
      Held (infoPtr s) p s u ∧ Packed p s u := by
  obtain ⟨p392,a396⟩ := a392.subReg e last h.held.infoPtr (.inr (valid 10 (by decide)))
    (.inr (valid 24 (by decide))) 5 (valid 5 (by decide)) site392
  have count : offset (stack s) (192+ infoLen s) - infoPtr s = BitVec.ofNat 64 (infoLen s) := by
    rw [← addOffset];unfold infoPtr;bv_omega
  rw [count] at p392 a396
  have h396 := heldSet a396 h.held (by decide)
  have data : Payload p s t := ⟨h.key,h.data⟩
  obtain ⟨p396,a398⟩ := a396.store8 e h396.sp (written a396 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 184 site396
    (show stack s + sign_extend (m:=64) (184 : BitVec 12) = slot s 23 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs396 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 396) 396 u = touch base 396 true (slot s 23) 8 := by
    rw [show slot s 23 = reg u .x2+184 by rw [reg2 sp];rfl];rfl
  rw [obs396 _ h396.sp] at p396
  have d398 := slotDelta (i:=23) e (by decide) a398
  have h398 := heldSlot a398 h396 e (by decide) (by decide)
  obtain ⟨p398,a402⟩ := a398.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 104 site398
  rw [show (0 : Address) + sign_extend (m:=64) (104 : BitVec 12) = 104 from BitVec.zero_add _] at p398 a402
  have h402 := heldSet a402 h398 (by decide)
  obtain ⟨p402,a404⟩ := a402.store8 e h402.sp (written a402 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 168 site402
    (show stack s + sign_extend (m:=64) (168 : BitVec 12) = slot s 21 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs402 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 402) 402 u = touch base 402 true (slot s 21) 8 := by
    rw [show slot s 21 = reg u .x2+168 by rw [reg2 sp];rfl];rfl
  rw [obs402 _ h402.sp] at p402
  have d404 := slotDelta (i:=21) e (by decide) a404
  have h404 := heldSlot a404 h402 e (by decide) (by decide)
  obtain ⟨p404,a406⟩ := a404.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site404
  rw [show (0 : Address) + sign_extend (m:=64) (24 : BitVec 12) = 24 from BitVec.zero_add _] at p404 a406
  have h406 := heldSet a406 h404 (by decide)
  obtain ⟨p406,a408⟩ := a406.store8 e h406.sp (written a406 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 31 (by decide))) 176 site406
    (show stack s + sign_extend (m:=64) (176 : BitVec 12) = slot s 22 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs406 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 406) 406 u = touch base 406 true (slot s 22) 8 := by
    rw [show slot s 22 = reg u .x2+176 by rw [reg2 sp];rfl];rfl
  rw [obs406 _ h406.sp] at p406
  have d408 := slotDelta (i:=22) e (by decide) a408
  have h408 := heldSlot a408 h406 e (by decide) (by decide)
  obtain ⟨p408,a410⟩ := a408.store8 e h408.sp h408.length (.inr (valid 2 (by decide)))
    (.inr (valid 22 (by decide))) 272 site408
    (show stack s + sign_extend (m:=64) (272 : BitVec 12) = slot s 34 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs408 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 408) 408 u = touch base 408 true (slot s 34) 8 := by
    rw [show slot s 34 = reg u .x2+272 by rw [reg2 sp];rfl];rfl
  rw [obs408 _ h408.sp] at p408
  have d410 := slotDelta (i:=34) e (by decide) a410
  have h410 := heldSlot a410 h408 e (by decide) (by decide)
  obtain ⟨p410,a414⟩ := a410.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 208 site410
  rw [show (0 : Address) + sign_extend (m:=64) (208 : BitVec 12) = 208 from BitVec.zero_add _] at p410 a414
  have h414 := heldSet a414 h410 (by decide)
  obtain ⟨p414,a416⟩ := a414.store8 e h414.sp (written a414 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 280 site414
    (show stack s + sign_extend (m:=64) (280 : BitVec 12) = slot s 35 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs414 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 414) 414 u = touch base 414 true (slot s 35) 8 := by
    rw [show slot s 35 = reg u .x2+280 by rw [reg2 sp];rfl];rfl
  rw [obs414 _ h414.sp] at p414
  have d416 := slotDelta (i:=35) e (by decide) a416
  have h416 := heldSlot a416 h414 e (by decide) (by decide)
  obtain ⟨p416,a420⟩ := a416.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 88 site416
  rw [show (0 : Address) + sign_extend (m:=64) (88 : BitVec 12) = 88 from BitVec.zero_add _] at p416 a420
  have h420 := heldSet a420 h416 (by decide)
  obtain ⟨p420,a422⟩ := a420.store8 e h420.sp (written a420 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 488 site420
    (show stack s + sign_extend (m:=64) (488 : BitVec 12) = slot s 61 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs420 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 420) 420 u = touch base 420 true (slot s 61) 8 := by
    rw [show slot s 61 = reg u .x2+488 by rw [reg2 sp];rfl];rfl
  rw [obs420 _ h420.sp] at p420
  have d422 := slotDelta (i:=61) e (by decide) a422
  have h422 := heldSlot a422 h420 e (by decide) (by decide)
  have k0 := data.keep e d398 (by decide) (by decide) (by decide)
  have k1 := k0.keep e d404 (by decide) (by decide) (by decide)
  have k2 := k1.keep e d408 (by decide) (by decide) (by decide)
  have k3 := k2.keep e d410 (by decide) (by decide) (by decide)
  have k4 := k3.keep e d416 (by decide) (by decide) (by decide)
  have k5 := k4.keep e d422 (by decide) (by decide) (by decide)
  refine ⟨_,p392.trans (p396.trans (p398.trans (p402.trans (p404.trans (p406.trans (p408.trans (p410.trans (p414.trans (p416.trans (p420)))))))))),a422,h422,k5,?_,?_,?_,?_,?_,?_⟩
  · exact (slotKept (i:=61) (j:=21) e (by decide) (by decide) (by decide) a422).trans
      ((slotKept (i:=35) (j:=21) e (by decide) (by decide) (by decide) a416).trans
      ((slotKept (i:=34) (j:=21) e (by decide) (by decide) (by decide) a410).trans
      ((slotKept (i:=22) (j:=21) e (by decide) (by decide) (by decide) a408).trans
      (slotValue (i:=21) e (by decide) a404))))
  · exact (slotKept (i:=61) (j:=22) e (by decide) (by decide) (by decide) a422).trans
      ((slotKept (i:=35) (j:=22) e (by decide) (by decide) (by decide) a416).trans
      ((slotKept (i:=34) (j:=22) e (by decide) (by decide) (by decide) a410).trans
      (slotValue (i:=22) e (by decide) a408)))
  · exact (slotKept (i:=61) (j:=23) e (by decide) (by decide) (by decide) a422).trans
      ((slotKept (i:=35) (j:=23) e (by decide) (by decide) (by decide) a416).trans
      ((slotKept (i:=34) (j:=23) e (by decide) (by decide) (by decide) a410).trans
      ((slotKept (i:=22) (j:=23) e (by decide) (by decide) (by decide) a408).trans
      ((slotKept (i:=21) (j:=23) e (by decide) (by decide) (by decide) a404).trans
      (slotValue (i:=23) e (by decide) a398)))))
  · exact (slotKept (i:=61) (j:=34) e (by decide) (by decide) (by decide) a422).trans
      ((slotKept (i:=35) (j:=34) e (by decide) (by decide) (by decide) a416).trans
      (slotValue (i:=34) e (by decide) a410))
  · exact (slotKept (i:=61) (j:=35) e (by decide) (by decide) (by decide) a422).trans
      (slotValue (i:=35) e (by decide) a416)
  · exact slotValue (i:=61) e (by decide) a422

end Quic.ExpandLabel.RISCV64
