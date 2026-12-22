import Proofs.QuicExpandLabelRISCV64Core
import Proofs.QuicExpandLabelRISCV64Forms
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

structure CopyArgs (tag : Address) (p : Placement) (base src : Address) (s t : RAMMachine) (pc off len : Nat) : Prop where
  pos : At p base s t pc
  held : Held tag p s t
  dest : HasWord t 10 (cursor (stack s) off)
  source : HasWord t 11 src
  count : HasWord t 12 (BitVec.ofNat 64 len)

structure Spilled (tag : Address) (p : Placement) (base src : Address) (s t : RAMMachine) (pc off len : Nat) : Prop where
  pos : At p base s t pc
  held : Held tag p s t
  dest : HasWord t 10 (cursor (stack s) off)
  source : HasWord t 11 src
  count : rd p t (slot s 72) = BitVec.ofNat 64 len
  last : rd p t (slot s 73) = cursor (stack s) (off+len)

theorem Spilled.other (h : Spilled tag p base src s t pc off len)
    (pos : At p base s (set t next 12 v) pc2) :
    Spilled tag p base src s (set t next 12 v) pc2 off len :=
  ⟨pos,h.held.set (by decide),h.dest.keep (by decide),h.source.keep (by decide),h.count,h.last⟩

theorem slotDelta (e : Entry p base s perm) (hi : i < 74)
    (_ : At p base s (store p t next (slot s i) 8 v) pc) :
    Delta (stack s) (8 * i) 8 (view p t).byteAt
      (view p (store p t next (slot s i) 8 v)).byteAt :=
  storeDelta (i:=8 * i) (t:=t) (next:=next) (d:=v) e (slotGrant e hi) (by omega) (by omega)

def spillLog (base sp : Address) (i : Nat) :=
  [touch base i true (sp+576) 8,quiet base (i+4),touch base (i+6) true (sp+584) 8]

theorem spill (e : Entry p base s perm) (q : Site i) (h : CopyArgs tag p base src s t i off len) :
    ∃ u, Path base t (spillLog base (stack s) i) u ∧ Spilled tag p base src s u (i+10) off len ∧
      Delta (stack s) 576 16 (view p t).byteAt (view p u).byteAt := by
  obtain ⟨p0,a4⟩ := h.pos.store8 e h.held.sp h.count (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 576 q.op0
    (show stack s + sign_extend (m:=64) (576 : BitVec 12) = slot s 72 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  obtain ⟨p4,a6⟩ := a4.addReg e h.count.stored h.dest.stored (.inr (valid 12 (by decide)))
    (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) q.op4
  have adv : BitVec.ofNat 64 len + cursor (stack s) off = cursor (stack s) (off+len) :=
    (BitVec.add_comm _ _).trans (addOffset _ _ _)
  rw [adv] at p4 a6
  have f := heldSet a6 (h.held.save e (by decide) (by decide)) (by decide)
  obtain ⟨p6,a10⟩ := a6.store8 e f.sp (written a6 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 584 q.op6
    (show stack s + sign_extend (m:=64) (584 : BitVec 12) = slot s 73 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have ev0 : observe (offset base i) i t = touch base i true (stack s+576) 8 := q.obs0 base h.held.sp
  rw [ev0] at p0
  rw [q.obs4] at p4
  have ev6 : ∀ m, HasWord m 2 (stack s) →
      observe (offset base (i+4+2)) (i+4+2) m = touch base (i+6) true (stack s+584) 8 :=
    fun _ sp => q.obs6 base sp
  rw [ev6 _ f.sp] at p6
  refine ⟨_,p0.trans (p4.trans p6),⟨a10,f.save e (by decide) (by decide),
    (carried a6 h.dest.stored (by decide)).stored,(carried a6 h.source.stored (by decide)).stored,?_,?_⟩,?_⟩
  · exact (slotOther e (by decide : 73 < 74) (by decide : 72 < 74) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 72 < 74)) _)
  · exact storedWord e (slotGrant e (by decide : 73 < 74)) _
  · have left := slotDelta (i:=72) e (by decide) a4
    have right := slotDelta (i:=73) e (by decide) a10
    exact (left.widen (k:=576) (l:=16) (floor e) (by decide) (by decide) (by decide)).trans
      (right.widen (k:=576) (l:=16) (floor e) (by decide) (by decide) (by decide))

end Quic.ExpandLabel.RISCV64
