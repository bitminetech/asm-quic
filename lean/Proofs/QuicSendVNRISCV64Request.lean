import Proofs.QuicSendVNRISCV64Length
import Proofs.QuicSendVNRISCV64Jump
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


theorem scratchRead (e : Entry p base s perm) :
    readAt p s (offset (pointers s).scratch 8) 8 :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr rfl,8,by decide,rfl,
    alignedOffset _ e.geometry.scratchAlign _ (by decide)⟩))))))

theorem actionNat (e : Entry p base s perm) :
    (actionPC base).toNat = base.toNat - 45200 := by
  have := e.before
  rw [actionPC,BitVec.toNat_sub];simp;omega

theorem actionAligned (e : Entry p base s perm) :
    (actionPC base).toNat % 4 = 0 := by
  rw [actionNat e];have := e.aligned;omega

def requestLog (base : Address) (s : RAMMachine) : List Event :=
  [touch base 52 true (stack s+128) 8,touch base 54 true (stack s+136) 8,
    touch base 56 false ((pointers s).scratch+8) 8,quiet base 60,quiet base 62,quiet base 64]

structure Prepared (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (actionPC base)
  link : t.regs.get? .x1 = some (base+68)
  full : Frame s t (writes p s)
  sp : HasWord t 2 (stack s)
  header : HasWord t 18 (pointers s).header
  event : HasWord t 21 (pointers s).event
  node : HasWord t 25 (pointers s).node
  scratch : HasWord t 26 (pointers s).scratch
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t
  size : HasWord t 19 (BitVec.ofNat 64 (packetSize (data p s).d (data p s).s))
  list : HasWord t 10 (data p s).actions
  src : HasWord t 11 (stack s+128)
  dst : HasWord t 12 (stack s+144)
  kind : rd p t (slot s 16) = 1
  amount : rd p t (slot s 17) = BitVec.ofNat 64 (data p s).size

theorem request (e : Entry p base s perm) (h : Sized p base s t) :
    ∃ u, Path base t (requestLog base s) u ∧ Prepared p base s u := by
  obtain ⟨p52,a54⟩ := h.pos.store8 e h.sp h.kind (.inr (valid 2 (by decide))) (.inr (valid 10 (by decide)))
    128 site52 (show stack s + sign_extend (m:=64) (128 : BitVec 12) = slot s 16 from rfl)
    (slotGrant p s (by decide)) (slotAligned e (by decide))
  obtain ⟨p54,a56⟩ := a54.store8 e h.sp.stored h.amount.stored (.inr (valid 2 (by decide)))
    (.inr (valid 11 (by decide))) 136 site54
    (show stack s + sign_extend (m:=64) (136 : BitVec 12) = slot s 17 from rfl)
    (slotGrant p s (by decide)) (slotAligned e (by decide))
  have f54 := slotFrame e (i:=16) (by decide) h.frame a54.frame
  have f56 := slotFrame e (i:=17) (by decide) f54 a56.frame
  obtain ⟨p56,a60⟩ := a56.load8 e h.scratch.stored.stored (.inr (valid 26 (by decide))) 10
    (valid 10 (by decide)) 8 site56 (show (pointers s).scratch + sign_extend (m:=64) (8 : BitVec 12) =
      offset (pointers s).scratch 8 from rfl) (scratchRead e)
      (alignedOffset _ e.geometry.scratchAlign 8 (by decide))
  rw [a56.read e e.geometry.scratch (by decide)] at p56 a60
  obtain ⟨p60,a62⟩ := a60.addi e (carried a60 h.sp.stored.stored (by decide))
    (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 128 site60
  obtain ⟨p62,a64⟩ := a62.addi e (carried a62 (carried a60 h.sp.stored.stored (by decide)) (by decide))
    (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 144 site62
  obtain ⟨p64,pc,ra,full⟩ := a64.call e (-45264) site64
    (show offset base 64 + (-45264 : BitVec 21).signExtend 64 = actionPC base by
      rw [offset,BitVec.add_assoc,actionPC,BitVec.sub_eq_add_neg];rfl) (by have := actionAligned e;omega)
  rw [obs52 base h.sp] at p52
  rw [obs54 base h.sp.stored] at p54
  rw [obs56 base h.scratch.stored.stored] at p56
  refine ⟨_,p52.trans (p54.trans (p56.trans (p60.trans (p62.trans p64)))),pc,ra,full,
    (carried a64 (carried a62 (carried a60 (h.sp.stored.stored) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a64 (carried a62 (carried a60 (h.header.stored.stored) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a64 (carried a62 (carried a60 (h.event.stored.stored) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a64 (carried a62 (carried a60 (h.node.stored.stored) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a64 (carried a62 (carried a60 (h.scratch.stored.stored) (by decide)) (by decide)) (by decide)).call (by decide),
    ?_,⟨full.1,f56.2⟩,?_,(carried a64 (carried a62 (carried a60 (h.size.stored.stored) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a64 (carried a62 (written a60 (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a64 (written a62 (by decide)) (by decide)).call (by decide),(written a64 (by decide)).call (by decide),?_,?_⟩
  · apply initializedCall
    repeat apply initializedSet
    exact initializedStore (initializedStore h.init)
  · apply Slots.save e _ (by decide : 13 ≤ 17) (by decide)
    exact Slots.save e h.slots (by decide : 13 ≤ 16) (by decide)
  · exact (slotOther e (by decide : 17 < 20) (by decide : 16 < 20) (by decide)).trans
      (storedWord e (slotGrant p s (by decide : 16 < 20)) 1)
  · exact storedWord e (slotGrant p s (by decide : 17 < 20)) _

#print axioms request
end Quic.SendVN.RISCV64
