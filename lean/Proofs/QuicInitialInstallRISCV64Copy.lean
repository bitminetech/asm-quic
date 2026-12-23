import Expected.QuicInitialInstallRISCV64CopyEntry
import Proofs.QuicInstallKeysRISCV64Ready
import Proofs.QuicKeyUpdateRISCV64CopyState
import Proofs.QuicInitialInstallTransfers
import Proofs.QuicInitialInstallRISCV64Ready
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}

def source (p : Placement) (base : Address) (s : RAMMachine) (d : Direction) :=
  fromKey (atByte (bottom s) 2160) (role (pointers base s) (view p s).byteAt) d

def target (base : Address) (s : RAMMachine) (d : Direction) := dest (pointers base s) d

structure Held (p : Placement) (base : Address) (s t : RAMMachine) (done : List UInt8) : Prop where
  data : Prepared (bottom s) 2272 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt (atByte (bottom s) 2160) done
  sp : HasWord t 2 (stack s)
  connPtr : HasWord t 9 (conn s)
  slots : Slots p s t
  space : HasWord t 18 (conn s+344)
  client : HasWord t 19 (offset (stack s) 112)
  server : HasWord t 20 (offset (stack s) 160)

def appended (p : Placement) (base : Address) (s : RAMMachine) (done : List UInt8) (d : Direction) :=
  done ++ material (input (pointers base s) (count p s) (view p s).byteAt) d

open Quic.Copy.RISCV64 (callObservedState EntryInput callEvents entryEvents loopEvents iterationEvents
  ObservedReplay RegistersPreserved CopyScratch Snapshot destinationAt)
open Quic.HkdfExtract (inside)


open Quic.KeyUpdate.RISCV64 (Preserved preserveExit)

theorem mask (z : Address) (h : z.toNat % 8 = 0) : z &&& 7#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change z.toNat &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h


structure ForCopy (p : Placement) (base : Address) (s t : RAMMachine) (done : List UInt8)
    (d : Direction) (ret : Nat) : Prop where
  pc : t.regs.get? .PC = some (copyPC base)
  ra : t.regs.get? .x1 = some (offset base ret)
  held : Held p base s t done
  frame : Frame s t (writes p s)
  dest : HasWord t 10 (target base s d)
  src : HasWord t 11 (source p base s d)
  ptr : HasWord t 12 (slot s 26)
  amount : rd p t (slot s 26) = 48

def copyLog (p : Placement) (base : Address) (s : RAMMachine) (d : Direction) : List Quic.Copy.RISCV64.Event :=
  let pc := copyPC base
  [⟨pc,some (offset (stack s) 208,8),none⟩,⟨pc+2,none,none⟩,⟨pc+6,none,none⟩,
    ⟨pc+8,none,none⟩,⟨pc+10,none,none⟩] ++ loopEvents pc (source p base s d) (target base s d) 48 true

variable {ret : Nat}

theorem sourceAt (p : Placement) (base : Address) (s : RAMMachine) (d : Direction) :
    source p base s d = offset (stack s) 112 ∨ source p base s d = offset (stack s) 160 := by
  unfold source fromKey
  cases side (role (pointers base s) (view p s).byteAt) d <;>
    simp only [Quic.InitialDerive.Side.start,plus] <;> unfold atByte offset bottom stack <;> bv_omega

theorem ForCopy.run (h : ForCopy p base s t done d ret) (e : Entry p base s perm)
    (g : CopyResources p base s)
    (resume : (d.start = 272 ∧ ret = 88) ∨ (d.start = 320 ∧ ret = 178))
    (atPos : 272 + done.length = d.start) :
    ∃ u, ObservedReplay t (copyLog p base s d) u ∧
      (copyLog p base s d).length ≤ 7*48+9 ∧ At p base s u ret ∧
      Held p base s u (appended p base s done d) := by
  let q := copyInput base s t (source p base s d) d.start
  have ra : ret%2 = 0 := by omega
  have even := halfword_aligned_of_toNat (offset base ret) (by
    have := e.aligned
    simp [offset,BitVec.toNat_add];omega)
  have eq : q.eight = true := by
    change (((target base s d ||| source p base s d) &&& 7#64) == 0) = true
    have al : (source p base s d).toNat%8 = 0 :=
      keyAligned (i:=2160) (total e) (by decide) (by decide) _ _
    rw [BitVec.and_or_distrib_right,mask _ al,mask _ (show (target base s d).toNat%8 = 0 from
      e.buffers.aligned e.connAligned d)]
    rfl
  have length : (q.remaining (view p t)).toNat = 48 := by
    change (rd p t (slot s 26)).toNat = _
    rw [h.amount];rfl
  have sp : stackPointer t = stack s := by
    have r : t.regs.get? .x2 = some (stack s) := h.held.sp
    simp [stackPointer,r]
  have site : CopySite p base s (source p base s d) d.start 48 ret :=
    ⟨sourceAt _ _ _ _,rfl,resume⟩
  obtain ⟨ready,grants,placement⟩ := g t _ _ _ _ site h.frame sp h.pc h.ra h.dest h.src h.ptr h.amount
  obtain ⟨u,run,bound,pc,_,snap,regs,z,reach,exitEq⟩ :=
    callObservedState q (view p t) p.physical (offset base ret) ready even grants placement
  have preserve : Preserved t u := by rw [exitEq];exact preserveExit reach _
  unfold Snapshot at snap
  rw [length] at snap
  have own (j : Nat) (hj : j < 48) : writes p s (destinationAt q.dst p.physical j).toNat := by
    refine .inr (.inr ⟨d.start-272+j,by omega,?_⟩)
    have addr : q.dst = offset (conn s+616) (d.start-272) := by
      change offset (conn s+344) d.start = _
      cases d <;> unfold offset <;> rw [BitVec.add_assoc,BitVec.add_assoc] <;> rfl
    change (p.physical (offset (conn s+616) (d.start-272+j))).toNat = _
    rw [← addOffset,← addr];rfl
  have recent : Frame t u (writes p s) := by
    refine ⟨preserve.kept,?_⟩
    intro n hn
    apply snap.2
    intro j hj same
    exact hn (same.symm ▸ own j hj)
  have outside : ∀ a, ¬within (target base s d) 48 a →
      (view p u).byteAt a = (view p t).byteAt a := by
    intro a far
    apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
    apply snap.2
    intro j hj same
    have eq' := e.unique (offset q.dst j) a (own j hj) (BitVec.eq_of_toNat_eq same.symm)
    apply far
    rw [← eq']
    exact inside (e.buffers.target d).bound hj
  unfold callEvents entryEvents at run bound
  rw [length,eq,if_pos rfl] at run bound
  refine ⟨u,run,bound,⟨pc,frame_trans h.frame recent⟩,
    h.held.data.transfer e.buffers (total e) (by decide) d atPos ?_ outside,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have byte := congrArg (fun x : Option (BitVec 8) => x.getD 0) (snap.1 j hj)
    exact byte
  · exact (regs .x2 (by simp [CopyScratch])).trans h.held.sp
  · exact (regs .x9 (by simp [CopyScratch])).trans h.held.connPtr
  · intro j hj
    refine Eq.trans ?_ (h.held.slots j hj)
    apply mapped_agrees
    intro k hk
    apply outside
    intro hit
    apply (e.buffers.target d).apart _ hit
    change within _ _ (atByte (atByte (stack s) (8*j)) k)
    rw [plus];exact narrow e ((floor e).absolute (by omega))
  · exact (regs .x18 (by simp [CopyScratch])).trans h.held.space
  · exact (regs .x19 (by simp [CopyScratch])).trans h.held.client
  · exact (regs .x20 (by simp [CopyScratch])).trans h.held.server

#print axioms ForCopy.run
end Quic.InitialInstall.RISCV64
