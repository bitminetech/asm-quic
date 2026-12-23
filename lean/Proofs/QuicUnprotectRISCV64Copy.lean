import Proofs.QuicUnprotectRISCV64Stage
import Expected.QuicUnprotectRISCV64CopyEntry
import Proofs.QuicKeyUpdateRISCV64CopyState

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

open Quic.Copy.RISCV64 (callObservedState EntryInput callEvents entryEvents loopEvents iterationEvents
  ObservedReplay RegistersPreserved CopyScratch Snapshot destinationAt)
open Quic.HkdfExtract (inside)


open Quic.KeyUpdate.RISCV64 (Preserved preserveExit)


structure Sampled (p : Placement) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  key : HasWord t 9 (keys s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  slots : Slots p s t
  init : Native.Initialized t
  copied : Copied (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt

structure ForCopy (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (copyPC base)
  ra : t.regs.get? .x1 = some (offset base 92)
  held : Armed p s t
  frame : Frame s t (writes p s)
  ptr : HasWord t 12 (slot s 14)

def copyLog (base : Address) (s : RAMMachine) : List Quic.Copy.RISCV64.Event :=
  let pc := copyPC base
  [⟨pc,some (offset (stack s) 112,8),none⟩,⟨pc+2,none,none⟩,⟨pc+6,none,none⟩,
    ⟨pc+8,none,none⟩,⟨pc+10,none,none⟩] ++ loopEvents pc (pointers s).source (pointers s).hp.sample 16 true

theorem Sampled.slotsKept (e : Entry p base s perm) (slots : Slots p s t)
    (same : ∀ a, ¬within (pointers s).hp.sample 16 a →
      (view p u).byteAt a = (view p t).byteAt a) : Slots p s u := by
  intro j hj
  refine Eq.trans ?_ (slots j hj)
  apply mapped_agrees
  intro k hk
  apply same
  intro hit
  apply e.buffers.dst.apart _ hit
  change within _ _ (atByte (atByte (stack s) (8*j)) k)
  rw [plus];exact narrow e ((floor e).absolute (by omega))

theorem ForCopy.run (h : ForCopy p base s t) (e : Entry p base s perm)
    (g : CopyResources p base s) (fit : (pointers s).fits)
    (al : (pointers s).source.toNat%8 = 0) :
    ∃ u, ObservedReplay t (copyLog base s) u ∧
      (copyLog base s).length ≤ 7*16+9 ∧ At p base s u 92 ∧ Sampled p s u := by
  let q := copyInput base s t
  have even := halfword_aligned_of_toNat (offset base 92) (by
    have := e.aligned
    simp [offset,BitVec.toNat_add];omega)
  have eq : q.eight = true := by
    change ((((pointers s).hp.sample ||| (pointers s).source) &&& 7#64) == 0) = true
    exact beq_iff_eq.mpr ((alignedPair _ _ (e.buffers.child (Nat.le_refl _)).sampleAligned).mpr al)
  have length : (q.remaining (view p t)).toNat = 16 := by
    change (rd p t (slot s 14)).toNat = _
    rw [h.held.count];rfl
  have sp : stackPointer t = stack s := by
    have r : t.regs.get? .x2 = some (stack s) := h.held.sp
    simp [stackPointer,r]
  obtain ⟨ready,grants,placement⟩ := g fit al t h.frame sp h.pc h.ra h.held.dst h.held.src h.ptr h.held.count
  obtain ⟨u,run,bound,pc,_,snap,regs,z,reach,exitEq⟩ :=
    callObservedState q (view p t) p.physical (offset base 92) ready even grants placement
  have preserve : Preserved t u := by rw [exitEq];exact preserveExit reach _
  unfold Snapshot at snap
  rw [length] at snap
  have own (j : Nat) (hj : j < 16) : writes p s (destinationAt q.dst p.physical j).toNat := by
    exact .inr (.inr ⟨j,by omega,rfl⟩)
  have recent : Frame t u (writes p s) := by
    refine ⟨preserve.kept,?_⟩
    intro n hn
    apply snap.2
    intro j hj same
    exact hn (same.symm ▸ own j hj)
  have outside : ∀ a, ¬within (pointers s).hp.sample 16 a →
      (view p u).byteAt a = (view p t).byteAt a := by
    intro a far
    apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
    apply snap.2
    intro j hj same
    have eq' := e.unique (offset q.dst j) a (own j hj) (BitVec.eq_of_toNat_eq same.symm)
    apply far
    rw [← eq']
    exact inside e.buffers.dst.bound hj
  unfold callEvents entryEvents at run bound
  rw [length,eq,if_pos rfl] at run bound
  refine ⟨u,run,bound,⟨pc,frame_trans h.frame recent⟩,?_,?_,?_,?_,?_,
    Sampled.slotsKept e h.held.slots outside,preserve.init h.held.init,?_,?_⟩
  · exact (regs .x2 (by simp [CopyScratch])).trans h.held.sp
  · exact (regs .x9 (by simp [CopyScratch])).trans h.held.key
  · exact (regs .x18 (by simp [CopyScratch])).trans h.held.packet
  · exact (regs .x19 (by simp [CopyScratch])).trans h.held.off
  · exact (regs .x22 (by simp [CopyScratch])).trans h.held.scratch
  · intro j hj
    have byte := congrArg (fun x : Option (BitVec 8) => x.getD 0) (snap.1 j hj)
    exact byte.trans (h.held.same _ (fun hit => (e.buffers.source fit).away hj (narrow e hit)))
  · intro a off free
    exact (outside _ free).trans (h.held.same a fun hit => off (narrow e hit))

#print axioms ForCopy.run
end Quic.Unprotect.RISCV64
