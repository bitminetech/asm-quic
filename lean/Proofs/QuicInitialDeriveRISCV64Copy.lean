import Proofs.QuicInitialDeriveRISCV64Init
import Proofs.QuicInitialDeriveRISCV64Upper
import Expected.QuicInitialDeriveRISCV64CopyEntry
import Proofs.QuicKeyUpdateRISCV64CopyState

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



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


structure ForCopy (p : Placement) (base : Address) (s t : RAMMachine) (src : Address)
    (k n ret : Nat) : Prop where
  pc : t.regs.get? .PC = some (copyPC base)
  ra : t.regs.get? .x1 = some (offset base ret)
  held : Held p s t
  frame : Frame s t (writes p s)
  dest : HasWord t 10 (offset (stack s) k)
  source : HasWord t 11 src
  ptr : HasWord t 12 (slot s 50)
  amount : rd p t (slot s 50) = BitVec.ofNat 64 n

def copyLog (base : Address) (s : RAMMachine) (src : Address) (k n : Nat) : List Quic.Copy.RISCV64.Event :=
  let pc := copyPC base
  [⟨pc,some (offset (stack s) 400,8),none⟩,⟨pc+2,none,none⟩,⟨pc+6,none,none⟩,
    ⟨pc+8,none,none⟩,⟨pc+10,none,none⟩] ++ loopEvents pc src (offset (stack s) k) n true

variable {ret : Nat}

theorem ForCopy.run (h : ForCopy p base s t src k n ret) (e : Entry p base s perm)
    (g : CopyResources p base s) (site : CopySite p base s src k n ret)
    (span : Quic.ExpandLabel.Span (bottom s) 2048 src n) :
    ∃ u, ObservedReplay t (copyLog base s src k n) u ∧
      (copyLog base s src k n).length ≤ 7*n+9 ∧ At p base s u ret ∧ Held p s u ∧
      Quic.HkdfExtract.Delta (stack s) k n (view p t).byteAt (view p u).byteAt ∧
      ∀ i < n, (view p u).byteAt (offset (offset (stack s) k) i) = (view p s).byteAt (offset src i) := by
  have fit : 136 ≤ k ∧ k+n ≤ 208 ∧ k%8 = 0 ∧ ret%2 = 0 ∧ src.toNat%8 = 0 := by
    rcases site with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨by decide,by decide,by decide,by decide,e.poolAligned⟩
    · exact ⟨by decide,by have := e.length;omega,by decide,by decide,alignedOffset _ e.cidAligned 8 (by decide)⟩
  obtain ⟨lo,hi,al,ra,aligned⟩ := fit
  let q := copyInput base s t src k
  have even := halfword_aligned_of_toNat _ (addEven e ra)
  have eq : q.eight = true := by
    change (((atByte (stack s) k ||| src) &&& 7#64) == 0) = true
    rw [BitVec.and_or_distrib_right,mask _ aligned,mask _ ((floor e).mod8 (by omega) al)]
    rfl
  have length : (q.remaining (view p t)).toNat = n := by
    change (rd p t (slot s 50)).toNat = _
    rw [h.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sp : stackPointer t = stack s := by
    have r : t.regs.get? .x2 = some (stack s) := h.held.sp
    simp [stackPointer,r]
  obtain ⟨ready,grants,placement⟩ := g t _ _ _ _ site h.frame h.held.init sp h.pc h.ra h.dest h.source h.ptr h.amount
  obtain ⟨u,run,bound,pc,_,snap,regs,z,reach,exitEq⟩ :=
    callObservedState q (view p t) p.physical (offset base ret) ready even grants placement
  have preserve : Preserved t u := by rw [exitEq];exact preserveExit reach _
  unfold Snapshot at snap
  rw [length] at snap
  have own (j : Nat) (hj : j < n) : writes p s (destinationAt q.dst p.physical j).toNat := by
    refine .inl ⟨1632+(k+j),by omega,?_⟩
    change (p.physical (atByte (bottom s) (1632+(k+j)))).toNat = _
    rw [← Quic.HkdfExtract.plus,stackAt,← Quic.HkdfExtract.plus]
    rfl
  have recent : Frame t u (writes p s) := by
    refine ⟨preserve.kept,?_⟩
    intro n hn
    apply snap.2
    intro j hj same
    exact hn (same.symm ▸ own j hj)
  have d : Quic.HkdfExtract.Delta (stack s) k n (view p t).byteAt (view p u).byteAt := by
    intro a far
    apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
    apply snap.2
    intro j hj same
    have eq := e.unique (offset q.dst j) a (own j hj) (BitVec.eq_of_toNat_eq same.symm)
    apply far
    rw [← eq]
    exact inside ((floor e).segment (by omega) (by omega)) hj
  unfold callEvents entryEvents at run bound
  rw [length,eq,if_pos rfl] at run bound
  refine ⟨u,run,bound,⟨pc,frame_trans h.frame recent⟩,⟨?_,?_,?_,?_,preserve.init h.held.init,?_,?_⟩,d,?_⟩
  · exact (regs .x2 (by simp [CopyScratch])).trans h.held.sp
  · exact (regs .x19 (by simp [CopyScratch])).trans h.held.arg
  · exact (regs .x18 (by simp [CopyScratch])).trans h.held.outPtr
  · exact (regs .x9 (by simp [CopyScratch])).trans h.held.cidPtr
  · intro j hj
    exact (wordSame (k:=8*j) e d (by omega) (by omega) (by omega)).trans (h.held.slots j hj)
  · intro a ha
    exact (d.outside (floor e) (by omega) (by omega) ha).trans (h.held.same _ ha)
  · intro j hj
    have byte := congrArg (fun x : Option (BitVec 8) => x.getD 0) (snap.1 j hj)
    exact byte.trans (h.held.same _ (fun hit => span.away hj (narrow e hit)))

#print axioms ForCopy.run
end Quic.InitialDerive.RISCV64
