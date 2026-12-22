import Proofs.QuicSendVNRISCV64Return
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


open Quic.Action.Registered (Completed rollbackBytes)
open Quic.Action (append_eq_none append_eq_some)
open Quic.HeapFree.RISCV64 (Condition)

def declinedLog (base : Address) (s : RAMMachine) :=
  quiet base 68 :: restoreLog base (stack s)

theorem fitIff (p : Placement) (s : RAMMachine) (base : Address) :
    Fits (inputs (view p s).byteAt (rd p s) (pointers s)) ↔ (keyAt p base s).fits := by
  unfold Fits
  rw [size_eq]
  rfl

theorem Prepared.prior (h : Prepared p base s t) (e : Entry p base s perm) :
    ∀ a, stackFree s a → (view p t).byteAt a = (view p s).byteAt a :=
  fun _ ha => congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.frame.2 _ (e.stackSep ha).1)

theorem rejected (e : Entry p base s perm) (h : Prepared p base s t) (r : Returned p base s u)
    (done : Completed (keyAt p base s) 1 (view p t).byteAt (view p u).byteAt)
    (short : ¬ (keyAt p base s).fits) :
    ∃ v, Path base u (declinedLog base s) v ∧ Exit p s v := by
  have failed : (keyAt p base s).commit 1 = none := append_eq_none (Nat.lt_of_not_ge short)
  have status : HasWord u 10 1 := by
    have st := r.status
    rw [failed] at st
    exact st
  obtain ⟨p68,a404⟩ := r.pos.branch e status (.inr (valid 10 (by decide))) (zero _) (.inl rfl)
    .ne 336 site68 (dest:=404) (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [show Condition.ne.holds 1 0 = true by decide,if_true] at p68 a404
  obtain ⟨v,path,pc,sp,nv,mem,frame⟩ := restorePath e ⟨a404,r.sp.jump,r.slots⟩
  refine ⟨v,p68.trans path,pc,sp,nv,frame,?_⟩
  have keep (a : Address) (ha : stackFree s a) : (view p v).byteAt a = (view p s).byteAt a := by
    have eq := rollbackBytes (contract e) done short
    change v.mem = u.mem at mem
    have same : (view p v).byteAt a = (view p u).byteAt a := by simp only [view,mem]
    rw [same,eq]
    exact h.prior e _ ha
  apply no_space (mt (fitIff p s base).mp short) _ _ keep
  · apply mapped_agrees
    intro j hj
    exact keep _ (e.geometry.node.word 256 (by decide) j hj).1
  · apply mapped_agrees
    intro j hj
    exact keep _ (e.geometry.queue.word 16 (by have := e.geometry.used;omega) j hj).1

abbrev readySlot (p : Placement) (s : RAMMachine) :=
  Slot (data p s) (pointers s) (stackFree s) (fun _ => True)

theorem ready (e : Entry p base s perm) (h : Prepared p base s t)
    (done : Completed (keyAt p base s) 1 (view p t).byteAt (view p u).byteAt)
    (fit : (keyAt p base s).fits) :
    Reserved (data p s) (view p s).byteAt (view p u).byteAt (stackFree s) ∧
      rd p u (slot s 18) = BitVec.ofNat 64 (data p s).used := by
  have out : ∀ a, stackFree s a → Outside a (stack s+144) 8 := by
    intro a sep
    have := stackNat e
    have lo := e.lower
    have bound : (stack s+144).toNat = (stack s).toNat+144 := offset_nat _ 144 (by omega)
    unfold stackFree at sep
    unfold Outside
    omega
  unfold keyAt at done
  obtain ⟨res,amount⟩ := reserve done fit e.geometry.queue.bound (h.prior e) out
  exact ⟨res,readBytes (endian _ _) amount⟩

#print axioms rejected
#print axioms ready
end Quic.SendVN.RISCV64
