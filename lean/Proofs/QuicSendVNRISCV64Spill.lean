import Proofs.QuicSendVNRISCV64Core
import Proofs.QuicSendVNRISCV64Forms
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


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

structure CopyArgs (p : Placement) (base src : Address) (s t : RAMMachine) (pc off len : Nat) : Prop where
  pos : At p base s t pc
  held : Held p s t (off = 24)
  dest : HasWord t 10 (cursor (data p s) off)
  source : HasWord t 11 src
  count : HasWord t 12 (BitVec.ofNat 64 len)

structure Spilled (p : Placement) (base src : Address) (s t : RAMMachine) (pc off len : Nat) : Prop where
  pos : At p base s t pc
  held : Held p s t (off = 24)
  dest : HasWord t 10 (cursor (data p s) off)
  source : HasWord t 11 src
  count : rd p t (slot s 14) = BitVec.ofNat 64 len
  last : rd p t (slot s 15) = cursor (data p s) (off+len)

theorem Spilled.other (h : Spilled p base src s t pc off len)
    (pos : At p base s (set t next 12 v) pc2) :
    Spilled p base src s (set t next 12 v) pc2 off len :=
  ⟨pos,h.held.set (by decide),h.dest.keep (by decide),h.source.keep (by decide),h.count,h.last⟩

def spillLog (base sp : Address) (i : Nat) :=
  [touch base i true (sp+112) 8,quiet base (i+2),touch base (i+4) true (sp+120) 8]

theorem spill (e : Entry p base s perm) (q : Site i) (h : CopyArgs p base src s t i off len) :
    ∃ u, Path base t (spillLog base (stack s) i) u ∧ Spilled p base src s u (i+6) off len ∧
      ∀ a, stackFree s a → (view p u).byteAt a = (view p t).byteAt a := by
  obtain ⟨p0,a2⟩ := h.pos.store8 e h.held.sp h.count (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 112 q.op0
    (show stack s + sign_extend (m:=64) (112 : BitVec 12) = slot s 14 from rfl)
    (slotGrant p s (by decide)) (slotAligned e (by decide))
  obtain ⟨p2,a4⟩ := a2.addReg e h.count.stored h.dest.stored (.inr (valid 12 (by decide)))
    (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) q.op2
  have adv : BitVec.ofNat 64 len + cursor (data p s) off = cursor (data p s) (off+len) :=
    (BitVec.add_comm _ _).trans (addOffset _ _ _)
  rw [adv] at p2 a4
  have f := heldSet a4 (h.held.save e (by decide) (by decide)) (by decide)
  obtain ⟨p4,a6⟩ := a4.store8 e f.sp (written a4 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 120 q.op4
    (show stack s + sign_extend (m:=64) (120 : BitVec 12) = slot s 15 from rfl)
    (slotGrant p s (by decide)) (slotAligned e (by decide))
  have ev0 : observe (offset base i) i t = touch base i true (stack s+112) 8 := q.obs0 base h.held.sp
  rw [ev0] at p0
  rw [q.obs2] at p2
  have ev4 : ∀ m, HasWord m 2 (stack s) →
      observe (offset base (i+2+2)) (i+2+2) m = touch base (i+4) true (stack s+120) 8 :=
    fun _ sp => q.obs4 base sp
  rw [ev4 _ f.sp] at p4
  refine ⟨_,p0.trans (p2.trans p4),⟨a6,f.save e (by decide) (by decide),
    (carried a4 h.dest.stored (by decide)).stored,(carried a4 h.source.stored (by decide)).stored,?_,?_⟩,?_⟩
  · exact (slotOther e (by decide : 15 < 20) (by decide : 14 < 20) (by decide)).trans
      (storedWord e (slotGrant p s (by decide : 14 < 20)) _)
  · exact storedWord e (slotGrant p s (by decide : 15 < 20)) _
  · intro a ha
    exact (stackWriteKeep e (by decide : 15 < 20) ha).trans (stackWriteKeep e (by decide : 14 < 20) ha)

end Quic.SendVN.RISCV64
