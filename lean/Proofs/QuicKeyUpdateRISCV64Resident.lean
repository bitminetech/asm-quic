import Expected.QuicKeyUpdateRISCV64Outcome
import Proofs.QuicKeyUpdateRISCV64Restore
import Proofs.QuicAppKeysRISCV64Next
import Proofs.QuicKeyUpdateRISCV64CopyState
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}

structure Resident (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  owner : HasWord t 9 (conn s)
  init : Native.Initialized t
  slots : Slots p s t 13
  frame : Frame s t (writes p s)
  effect : Framed (bottom s) 1984 (pointers base s) (view p s).byteAt (view p t).byteAt

theorem Resident.spEq (r : Resident p base s t) : stackPointer t = stack s := by
  have h : t.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,h]

theorem Resident.connEq (r : Resident p base s t) : conn t = conn s := by
  have h : t.regs.get? .x9 = some (conn s) := r.owner
  simp [conn,h]

theorem Resident.available (r : Resident p base s t) : Available p base s t :=
  ⟨r.frame,r.spEq,r.connEq,r.effect⟩

theorem lowNat (e : Entry p base s perm) {n : Nat} (fit : n ≤ 1824) :
    (stack s - BitVec.ofNat 64 n).toNat = (stackPointer s).toNat-160-n := by
  have sn := stackNat e
  have := e.lower
  have eq : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have le : (BitVec.ofNat 64 n).toNat ≤ (stack s).toNat := by omega
  rw [BitVec.toNat_sub_of_le le,sn,eq]

theorem smaller (e : Entry p base s perm) {n : Nat} (fit : n ≤ 1824) :
    Covers (bottom s) 1984 (stack s - BitVec.ofNat 64 n) n := by
  have := e.lower
  have bot : (bottom s).toNat = (stackPointer s).toNat-1984 := by
    rw [bottom,BitVec.toNat_sub];simp;omega
  unfold Covers within
  rw [bot,lowNat e fit]
  intros
  omega

theorem scratch (e : Entry p base s perm) :
    Covers (stack s-1824) 1824 (pointers base s).nextTmp 32 := by
  have := e.lower
  have h : (stack s-192).toNat = (stackPointer s).toNat-160-192 := lowNat e (n:=192) (by decide)
  have g : (stack s-1824).toNat = (stackPointer s).toNat-160-1824 := lowNat e (n:=1824) (by decide)
  change Covers _ _ (offset (stack s-192) 112) _
  unfold Covers within
  rw [offset,offset_nat _ _ (by omega)]
  intros
  omega

theorem samePointers (pub : Public p s x) (base : Address) : pointers base s = pointers base x := by
  obtain ⟨sp,c,_⟩ := pub
  simp only [pointers,c,tmp,stack,sp]

theorem unchanged {scope : Nat → Prop} (h : Frame s t scope) (p : Placement)
    (a : Address) (sep : ¬scope (p.physical a).toNat) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.2 _ sep)


theorem initial (e : Entry p base s perm) (h : Pushed p base s t 13) :
    Resident p base s t ∧ Outside (bottom s) 1984
      (view p s).byteAt (view p t).byteAt :=
  ⟨⟨h.sp,h.owner,h.init,h.slots,h.pos.frame,fun a f _ => unchanged h.frame p a (e.stackAlias a f)⟩,
    fun a f => unchanged h.frame p a (e.stackAlias a f)⟩

theorem Resident.keepSlots (r : Resident p base s t) (e : Entry p base s perm)
    (recent : Frame t u (extra p s)) : Slots p s u 13 := by
  intro i hi
  refine Eq.trans ?_ (r.slots i hi)
  apply mapped_agrees
  intro j hj
  rw [slot,addOffset]
  exact unchanged recent p _ (e.expandSep _ (by omega))

theorem Resident.resume (r : Resident p base s t) (e : Entry p base s perm)
    (sp : u.regs.get? .x2 = t.regs.get? .x2)
    (regs : ∀ i < 13, savedGpr u i = savedGpr t i) (init : Native.Initialized u)
    (recent : Frame t u (extra p s))
    (stable : Framed (bottom s) 1984 (pointers base s) (view p t).byteAt (view p u).byteAt) :
    Resident p base s u :=
  ⟨sp.trans r.sp,(regs 2 (by decide)).trans r.owner,
    init,r.keepSlots e recent,frame_trans r.frame (frame_weaken recent (fun _ w => .inr w)),
    fun a f w => (stable a f w).trans (r.effect a f w)⟩

end Quic.KeyUpdate.RISCV64
