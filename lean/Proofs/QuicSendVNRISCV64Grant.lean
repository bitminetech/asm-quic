import Expected.QuicSendVNRISCV64Outcome
import Proofs.QuicSendVNRISCV64Request
import Proofs.QuicSendVNAction
import Proofs.QuicActionRISCV64Success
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


open Quic.Put24.Contract (Load)
open Quic.Action.Registered (address expectedReads expectedWrites)
open Quic.Action.RISCV64 (image)
variable {l : Load .linuxRV} {i j : Nat}

theorem targetPC (call : l.actualCall = base+64) : Quic.Action.Registered.continuation l = base+68 := by
  rw [Quic.Action.Registered.continuation,call,address,BitVec.add_assoc];rfl

theorem Prepared.listWord (h : Prepared p base s t) (e : Entry p base s perm)
    (hi : i+8 ≤ (data p s).extent) :
    rd p t (offset (data p s).actions i) = rd p s (offset (data p s).actions i) := by
  apply mapped_agrees
  intro j hj
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0)
    (h.frame.2 _ (e.stackSep (e.geometry.queue.word i hi j hj).1).1)

theorem atKey (e : Entry p base s perm) (h : Prepared p base s t)
    (pc : l.actualEntry = actionPC base) (call : l.actualCall = base+64) :
    Quic.Action.RISCV64.key l (launch p base s t) = keyAt p base s := by
  have count : rd p t (address (reg t .x10) 16) = rd p s ((data p s).actions+16) := by
    rw [reg10 h.list]
    exact h.listWord e (i:=16) (by have := e.geometry.used;omega)
  have size : (rd p t (address (reg t .x11) 8)).toNat = actionSize (data p s).d (data p s).s := by
    rw [reg11 h.src,show address (stack s+128) 8 = slot s 17 by
      rw [address,BitVec.add_assoc];rfl,h.amount,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Layout.size;have := (actionBounds e.geometry.dBound e.geometry.sBound).2.1;omega)]
    rfl
  change Quic.Action.Registered.Public.mk l.actualEntry (reg t .x10) (data p s).extent
    (reg t .x11) (reg t .x12) (reg t .x2) (Quic.Action.Registered.continuation l)
    (rd p t (address (reg t .x10) 16)).toNat (rd p t (address (reg t .x11) 8)).toNat = _
  rw [count,size,reg10 h.list,reg11 h.src,reg12 h.dst,reg2 h.sp,pc,targetPC call];rfl

theorem outsideOfFree {n : Nat} (no : ¬ owns p b n (p.physical a).toNat) : Outside a b n := by
  apply Classical.byContradiction
  intro out
  unfold Outside at out
  apply no
  refine ⟨a.toNat-b.toNat,by omega,?_⟩
  have eq : b + BitVec.ofNat 64 (a.toNat-b.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [offset_nat _ _ (by omega)]
    omega
  rw [eq]

theorem contract (e : Entry p base s perm) :
    Quic.Action.Registered.Geometry .linuxRV image (keyAt p base s) := by
  have lo := e.lower
  have hi := (stackPointer s).isLt
  have al := e.spAligned
  have c := stackNat e
  have aa : (stack s+128).toNat = (stack s).toNat+128 := offset_nat _ 128 (by omega)
  have bb : (stack s+144).toNat = (stack s).toNat+144 := offset_nat _ 144 (by omega)
  have z : Quic.Put24.Contract.Profile.linuxRV.stack = 0 := rfl
  refine actionGeometry e.geometry ?_ ?_ (by omega) (by omega) (by omega) (by omega) ?_
    45268 (by decide) (by decide +kernel) ?_
  · have : image.length ≤ 45200 := by decide +kernel
    rw [actionNat e]
    have := e.before
    omega
  · intro i hi
    have sep := e.action.text i hi
    refine ⟨?_,outsideOfFree (p:=p) (fun x => sep (.inr (.inr (.inl x)))),
      outsideOfFree (p:=p) (fun x => sep (.inr (.inr (.inr x))))⟩
    have nx := outsideOfFree (p:=p) (b:=stack s) (n:=160)
      (a:=offset (actionPC base) i) (fun x => sep (.inl x))
    have ny := outsideOfFree (p:=p) (b:=stack s-704) (n:=704)
      (a:=offset (actionPC base) i) (fun x => sep (.inr (.inl x)))
    unfold Outside at nx ny
    have low : (stack s-704).toNat = (stackPointer s).toNat-864 := by
      rw [BitVec.toNat_sub];simp;omega
    unfold stackFree
    omega
  · intro p hp hq;unfold stackFree;omega
  · unfold offset actionPC;bv_omega

end Quic.SendVN.RISCV64
