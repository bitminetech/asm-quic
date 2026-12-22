import Proofs.QuicSendVNARM64Request
import Proofs.QuicSendVNAction
import Proofs.QuicActionARM64Call
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.Action.Registered (address imageArm)

def keyAt (base : Address) (s : State) :=
  actionKey (data s) (actionPC base) (stack s+112) (stack s+128) (stack s) (base+84)

def launch (s t : State) : Quic.Action.ARM64.Input :=
  ⟨t,(data s).extent⟩

variable {l : Load os.profile}

theorem targetPC (call : l.actualCall = base+80) : Quic.Action.Registered.continuation l = base+84 := by
  rw [Quic.Action.Registered.continuation,call,address,BitVec.add_assoc]
  cases os <;> rfl

theorem atKey (e : Entry os base s) (h : Prepared base s t)
    (pc : l.actualEntry = actionPC base) (call : l.actualCall = base+80) :
    Quic.Action.ARM64.key (os:=os) l (launch s t) = keyAt base s := by
  have count : t.mem.read64 (address (reg t 0) 16) = s.mem.read64 ((data s).actions+16) := by
    rw [h.list]
    exact h.localMem.list e 16 (by have := e.geometry.used;omega)
  have size : (t.mem.read64 (address (reg t 1) 8)).toNat = actionSize (data s).d (data s).s := by
    rw [h.src,address,show stack s+112+BitVec.ofNat 64 8 = stack s+120 by bv_omega,h.amount,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (actionBounds e.geometry.dBound e.geometry.sBound).2.1;omega)]
  change Quic.Action.Registered.Public.mk l.actualEntry (reg t 0) (data s).extent (reg t 1) (reg t 2)
    t.sp (Quic.Action.Registered.continuation l) (t.mem.read64 (address (reg t 0) 16)).toNat
    (t.mem.read64 (address (reg t 1) 8)).toNat = _
  rw [count,size,h.list,h.src,h.dst,h.sp,pc,targetPC call];rfl

theorem contract (e : Entry os base s) :
    Quic.Action.Registered.Geometry os.profile imageArm (keyAt base s) := by
  have z : os.profile.stack = 0 := by cases os <;> rfl
  have lo := e.room
  have hi := s.sp.isLt
  have al := spMod e
  have a : (stack s+112).toNat = s.sp.toNat-144+112 := slotNat e (i:=112) (by decide)
  have b : (stack s+128).toNat = s.sp.toNat-144+128 := slotNat e (i:=128) (by decide)
  have c := stackNat e
  refine actionGeometry e.geometry e.actionEnd e.actionFree
    (by omega) (by omega) (by omega) (by omega) ?_ 53652 (by decide) (by decide +kernel) ?_
  · intro p hp hq
    unfold stackFree
    omega
  · unfold offset actionPC
    bv_omega

theorem actionImage (e : Entry os base s) (h : Prepared base s t) :
    Quic.Action.ARM64.HasImage (actionPC base) t.mem := by
  intro i
  obtain ⟨al,ex,word⟩ := e.actionCode i
  have same (j : Nat) (hj : j < 4) :
      t.mem.cells (Quic.Action.ARM64.site (actionPC base) i.val + BitVec.ofNat 64 j) =
      s.mem.cells (Quic.Action.ARM64.site (actionPC base) i.val + BitVec.ofNat 64 j) := by
    change t.mem.cells (offset (actionPC base) (4*i.val) + BitVec.ofNat 64 j) =
      s.mem.cells (offset (actionPC base) (4*i.val) + BitVec.ofNat 64 j)
    rw [show offset (actionPC base) (4*i.val) + BitVec.ofNat 64 j =
        offset (actionPC base) (4*i.val+j) from plus _ _ _]
    have bound : i.val < 25 := i.isLt
    exact h.localMem.unchanged _ (e.actionFree _ (by change 4*i.val+j < 100;omega)).1
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans word⟩
  unfold Memory.canExec at *
  rw [allPerm_agrees s.mem t.mem _ _ _ same]
  exact ex

theorem grant (e : Entry os base s) (h : Prepared base s t)
    (pc : l.actualEntry = actionPC base) (call : l.actualCall = base+80)
    (identity : l.linkedEntry = Quic.Action.Registered.linkedEntry os.profile ∧
      l.linkedCall ∈ Quic.Action.Registered.linkedCalls os.profile) :
    Quic.Action.ARM64.Entry os l (launch s t) := by
  have key := atKey e h pc call
  have used := e.geometry.used
  have off : t.mem.read64 (address (reg t 0) 8) = 24 := by
    rw [h.list]
    exact (h.localMem.list e 8 (by omega)).trans e.geometry.queueOffset
  have len : (t.mem.read64 (reg t 0)).toNat = (data s).extent := by
    rw [h.list]
    have hi := h.localMem.list e 0 (by omega)
    simp [offset] at hi
    rw [hi];rfl
  refine ⟨identity,h.live,h.pc.trans pc.symm,by rw [pc];exact actionImage e h,
    by rw [key];exact contract e,h.ret.trans (targetPC call).symm,?_,off,len,?_,?_,?_,?_⟩
  · change t.sp.toNat % 16 = 0
    rw [h.sp,stackNat e]
    have := spMod e
    have := e.room
    omega
  · intro i w hw
    change t.mem.canRead (address (reg t 0) i) w = true
    rw [h.list]
    exact h.localMem.stable.keep.readable _ _ (e.listRead i w hw)
  · intro i w hw
    change t.mem.canWrite (address (reg t 0) i) w = true
    rw [h.list,Quic.MessageHash.ARM64.writable h.localMem.stable.keep]
    exact e.listWrite i w hw
  · intro i w hw
    change t.mem.canRead (address (reg t 1) i) w = true
    rw [h.src,show address (stack s+112) i = offset (s.sp-768) (736+i) by
      simp only [address,offset,stack,BitVec.ofNat_add,← BitVec.add_assoc]
      congr 1;bv_omega]
    exact h.localMem.stable.keep.readable _ _ (e.stackRead _ _ (by omega))
  · change t.mem.canWrite (reg t 2) 8 = true
    rw [h.dst,Quic.MessageHash.ARM64.writable h.localMem.stable.keep]
    exact e.writeStack 16 (by decide)

end Quic.SendVN.ARM64
