import Proofs.QuicSendVNRISCV64Queue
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


open Quic.Action.Registered (Completed)
open Quic.HeapFree.RISCV64 (Condition)

def acceptLog (base : Address) (s : RAMMachine) :=
  [quiet base 68,touch base 72 false (stack s+144) 8,
    touch base 74 false ((pointers s).scratch+8) 8,quiet base 78,quiet base 80]

theorem accepted (e : Entry p base s perm) (h : Prepared p base s t) (r : Returned p base s u)
    (done : Completed (keyAt p base s) 1 (view p t).byteAt (view p u).byteAt)
    (fit : (keyAt p base s).fits) :
    ∃ v, Path base u (acceptLog base s) v ∧ At p base s v 82 ∧ Held p s v True ∧
      HasWord v 21 (pointers s).event ∧
      Reserved (data p s) (view p s).byteAt (view p v).byteAt (stackFree s) := by
  obtain ⟨res,out⟩ := ready e h done fit
  have status : HasWord u 10 0 := by
    have st := r.status
    have eq : (keyAt p base s).commit 1 = some
        ⟨(data p s).count+(data p s).size,(data p s).used,(keyAt p base s).requestValue 1⟩ :=
      Quic.Action.append_eq_some fit
    rw [eq] at st
    exact st
  obtain ⟨p68,a72⟩ := r.pos.branch e status (.inr (valid 10 (by decide))) (zero _) (.inl rfl)
    .ne 336 site68 (dest:=404) (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [show Condition.ne.holds 0 0 = false by decide,Bool.false_eq_true,if_false] at p68 a72
  obtain ⟨p72,a74⟩ := a72.load8 e r.sp.skip (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    144 site72 (show stack s + sign_extend (m:=64) (144 : BitVec 12) = slot s 18 from rfl)
    (.inl ⟨rfl,18,by decide,rfl⟩) (slotAligned e (by decide))
  have amt : mappedBytes (view p (skipped u (offset base (68+4)))) (slot s 18) 8 =
      BitVec.ofNat 64 (data p s).used := out
  rw [amt] at p72 a74
  have sc := carried a74 r.scratch.skip (by decide)
  obtain ⟨p74,a78⟩ := a74.load8 e sc (.inr (valid 26 (by decide))) 5 (valid 5 (by decide)) 8 site74
    (show (pointers s).scratch + sign_extend (m:=64) (8 : BitVec 12) =
      offset (pointers s).scratch 8 from rfl) (scratchRead e)
    (alignedOffset _ e.geometry.scratchAlign 8 (by decide))
  rw [a74.read e e.geometry.scratch (by decide)] at p74 a78
  obtain ⟨p78,a80⟩ := a78.addReg e (carried a78 (written a74 (by decide)) (by decide))
    (written a78 (by decide)) (.inr (valid 10 (by decide))) (.inr (valid 5 (by decide)))
    10 (valid 10 (by decide)) site78
  have addr : BitVec.ofNat 64 (data p s).used + rd p s (offset (pointers s).scratch 8) =
      (data p s).slot := BitVec.add_comm _ _
  rw [addr] at p78 a80
  obtain ⟨p80,a82⟩ := a80.addReg e (zero _) (written a80 (by decide)) (.inl rfl)
    (.inr (valid 10 (by decide))) 20 (valid 20 (by decide)) site80
  rw [show (0 : Address) + (data p s).slot = (data p s).slot by bv_omega] at p80 a82
  rw [obs72 base r.sp.skip] at p72
  rw [obs74 base sc] at p74
  refine ⟨_,p68.trans (p72.trans (p74.trans (p78.trans p80))),a82,
    ⟨carried a82 (carried a80 (carried a78 (carried a74 (r.sp.skip) (by decide)) (by decide)) (by decide)) (by decide),
    carried a82 (carried a80 (carried a78 (carried a74 (r.header.skip) (by decide)) (by decide)) (by decide)) (by decide),
    carried a82 (carried a80 (carried a78 (carried a74 (r.size.skip) (by decide)) (by decide)) (by decide)) (by decide),written a82 (by decide),
    carried a82 (carried a80 (carried a78 (carried a74 (r.node.skip) (by decide)) (by decide)) (by decide)) (by decide),?_,r.slots⟩,
    carried a82 (carried a80 (carried a78 (carried a74 (r.event.skip) (by decide)) (by decide)) (by decide)) (by decide),res⟩
  intro _
  repeat apply initializedSet
  unfold skipped stage
  repeat apply Native.initialized_put
  exact r.init

#print axioms accepted
end Quic.SendVN.RISCV64
