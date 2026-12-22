import Proofs.QuicAppKeysRISCV64Resident
noncomputable section
namespace Quic.AppKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.AppKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {ra i : Nat} {x y : RAMMachine}

structure Prepared (p : Placement) (base : Address) (s t : RAMMachine) (ra : Nat) : Prop
    extends Resident p base s t where
  raEq : t.regs.get? .x1 = some (offset base ra)
  aligned : ra % 2 = 0
  inside : ra < 120

theorem Prepared.linkEq (r : Prepared p base s t ra) : link t = offset base ra := by
  simp [link,r.raEq]

theorem Prepared.ret (r : Prepared p base s t ra) (e : Entry p base s perm) :
    (link t).toNat % 2 = 0 := by
  have := e.aligned
  have := e.extent
  have := r.inside
  have := r.aligned
  rw [r.linkEq,offset,offset_nat _ _ (by omega)]
  omega

theorem Prepared.spAligned (r : Prepared p base s t ra) (e : Entry p base s perm) :
    (stackPointer t).toNat % 16 = 0 := by
  rw [r.spEq,stackNat e]
  have := e.lower
  have := e.spAligned
  omega

theorem Prepared.room (r : Prepared p base s t ra) (e : Entry p base s perm)
    {n : Nat} (fit : n ≤ 1824) : n ≤ (stackPointer t).toNat := by
  rw [r.spEq,stackNat e]
  have := e.lower
  omega

theorem Prepared.public (r : Prepared p base s t ra) (q : Prepared p base x y ra)
    (pub : Public p s x) : stackPointer t = stackPointer y ∧ link t = link y :=
  ⟨by rw [r.spEq,q.spEq,stack,stack,pub.1],r.linkEq.trans q.linkEq.symm⟩

theorem narrowStack {n k : Nat} {z : Address} (fit : n+k ≤ 1824) (loc : z = offset (bottom s) n)
    (w : owns p z k i) : extra p s i := by
  obtain ⟨j,hj,eq⟩ := w
  rw [loc,addOffset] at eq
  exact .inl ⟨n+j,by omega,eq⟩

theorem scope112 (w : owns p (stack s-112) 112 i) : extra p s i := by
  refine narrowStack (n:=1712) (by decide) ?_ w
  simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem scope224 (w : owns p (stack s-112-112) 112 i) : extra p s i := by
  refine narrowStack (n:=1600) (by decide) ?_ w
  simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem scope704 (w : owns p (stack s-112-592) 480 i) : extra p s i := by
  refine narrowStack (n:=1120) (by decide) ?_ w
  simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem scope1632 (w : owns p (stack s-1632) 1520 i) : extra p s i := by
  refine narrowStack (n:=192) (by decide) ?_ w
  simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem scope1744 (w : owns p (stack s-1744) 1632 i) : extra p s i := by
  refine narrowStack (n:=80) (by decide) ?_ w
  simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem scope1824 (w : owns p (stack s-1824) 1632 i) : extra p s i := by
  refine narrowStack (n:=0) (by decide) ?_ w
  simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem scope192 (w : owns p (stack s-192) 192 i) : extra p s i := by
  refine narrowStack (n:=1632) (by decide) ?_ w
  simp only [stack,bottom,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem poolPC (base : Address) :
    Quic.InstallKeys.RISCV64.childPC (installPC base) = Quic.NextRxKeys.RISCV64.childPC (nextPC base) := by
  simp only [installPC,nextPC,Quic.InstallKeys.RISCV64.childPC,Quic.NextRxKeys.RISCV64.childPC,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Quic.AppKeys.RISCV64
