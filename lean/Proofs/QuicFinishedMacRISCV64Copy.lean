import Proofs.QuicFinishedMacRISCV64Dispatch
import Proofs.QuicKeyUpdateRISCV64CopyState

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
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

structure Copied (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 124
  held : Resident p s t
  effect : Staged (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt

def copyLog (base : Address) (s : RAMMachine) : List Quic.Copy.RISCV64.Event :=
  let pc := copyPC base
  [⟨pc,some (offset (stack s) 384,8),none⟩,⟨pc+2,none,none⟩,⟨pc+6,none,none⟩,
    ⟨pc+8,none,none⟩,⟨pc+10,none,none⟩] ++ loopEvents pc (tls s+616) (offset (stack s) 192) 32 true

theorem loopLength (entry a b : Address) (n : Nat) :
    (loopEvents entry a b (8*n) true).length = 7*n+4 := by
  induction n generalizing a b with
  | zero =>
    rw [Nat.mul_zero,loopEvents,if_neg (by decide),if_pos rfl,loopEvents,if_neg (by decide),if_neg (by decide)]
    rfl
  | succ n ih =>
    rw [loopEvents,if_pos (by simp;omega)]
    simp only [iterationEvents,if_true,List.length_append,List.length_cons,List.length_nil,Nat.mul_succ,
      Nat.add_sub_cancel,ih]
    omega


theorem copyLength (base : Address) (s : RAMMachine) : (copyLog base s).length = 37 := by
  unfold copyLog
  rw [List.length_append,show 32 = 8*4 by decide,loopLength]
  rfl

theorem preservedRegs (h : RegistersPreserved t u) :
    ∀ j < 13, savedGpr u j = savedGpr t j := by
  intro j hj
  rcases indices hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [savedGpr] <;> apply h <;> simp [CopyScratch]


theorem copyCall (e : Entry p base s perm) (g : Grants p base s perm) (h : ReadyCopy p base s t) :
    ∃ u, ObservedReplay t (copyLog base s) u ∧ Copied p base s u := by
  let q := copyInput base s t
  have even := halfword_aligned_of_toNat _ (addEven e (i:=124) (by decide))
  have eq : q.eight = true := by
    change (((offset (stack s) 192 ||| (tls s+616)) &&& 7#64) == 0) = true
    rw [pairAligned e];rfl
  have length : (q.remaining (view p t)).toNat = 32 := by
    change (rd p t (slot s 48)).toNat = _
    rw [h.count];rfl
  obtain ⟨ready,grants,placement⟩ := g.copy t h.frame h.held.spEq h.pc h.ra h.dst h.fromAddr h.arg h.count
  obtain ⟨u,run,_,pc,_,snap,regs,z,reach,exitEq⟩ :=
    callObservedState q (view p t) p.physical (offset base 124) ready even grants placement
  have preserve : Preserved t u := by rw [exitEq];exact preserveExit reach _
  unfold Snapshot at snap
  rw [length] at snap
  have dest : q.dst = offset (bottom s) 1712 := localAddr s 192
  have own (j : Nat) (hj : j < 32) : writes p s (destinationAt q.dst p.physical j).toNat := by
    rw [dest,destinationAt,addOffset]
    exact .inl ⟨1712+j,by omega,rfl⟩
  have recent : Frame t u (writes p s) := by
    refine ⟨preserve.kept,?_⟩
    intro n hn
    apply snap.2
    intro j hj same
    exact hn (same.symm ▸ own j hj)
  have d : Quic.HkdfExtract.Delta (stack s) 192 32 (view p t).byteAt (view p u).byteAt := by
    intro a far
    apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
    apply snap.2
    intro j hj same
    have eq := e.unique (offset q.dst j) a (own j hj) (BitVec.eq_of_toNat_eq same.symm)
    apply far
    rw [← eq]
    exact inside ((floor e).segment (by decide) (by decide)) hj
  have keep (i : Nat) (hi : i < 192) :
      (view p u).byteAt (offset (stack s) i) = (view p t).byteAt (offset (stack s) i) :=
    d.kept (floor e) (by decide) (by omega) (by omega)
  unfold callEvents entryEvents at run
  rw [length,eq,if_pos rfl] at run
  refine ⟨u,run,⟨pc,frame_trans h.frame recent⟩,h.held.resume (regs .x2 (by simp [CopyScratch]))
    (preservedRegs regs) (preserve.init h.held.init) (fun i hi _ => keep i hi),
    staged e.buffers h.effect (keySame (fun i _ hi => keep i (by omega))) ?_ ?_⟩
  · intro j hj
    have byte := congrArg (fun x : Option (BitVec 8) => x.getD 0) (snap.1 j hj)
    rw [dest] at byte
    exact byte
  · exact fun a far => d.outside (floor e) (by decide) (by decide) (fun hit => far (narrow e hit))

#print axioms copyCall

end Quic.FinishedMac.RISCV64
