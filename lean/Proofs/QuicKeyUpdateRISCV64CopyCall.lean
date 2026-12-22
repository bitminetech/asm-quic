import Proofs.QuicKeyUpdateRISCV64Prepared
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


open Quic.Copy.RISCV64 (callObservedState EntryInput callEvents entryEvents loopEvents iterationEvents
  ObservedReplay RegistersPreserved CopyScratch Snapshot destinationAt)
open Quic.HkdfExtract (inside)

variable {i k ra : Nat} {src : Address}

structure ReadyCopy (p : Placement) (base : Address) (s t : RAMMachine) (src : Address)
    (i k ra : Nat) : Prop extends Prepared p base s t ra where
  pc : t.regs.get? .PC = some (copyPC base)
  dst : HasWord t 10 (field (pointers base s) i)
  fromAddr : HasWord t 11 src
  arg : HasWord t 12 (offset (stack s) 144)
  count : mappedBytes (view p t) (offset (stack s) 144) 8 = BitVec.ofNat 64 k

structure AfterCopy (p : Placement) (base : Address) (s t u : RAMMachine) (src : Address)
    (i k ra : Nat) : Prop extends Resident p base s u where
  pc : u.regs.get? .PC = some (offset base ra)
  copied : Copied (bottom s) 1984 (pointers base s) src i k (view p t).byteAt (view p u).byteAt
  regs : ∀ j < 13, savedGpr u j = savedGpr t j

def copyLog (base : Address) (s : RAMMachine) (src : Address) (i k : Nat) : List Quic.Copy.RISCV64.Event :=
  let pc := copyPC base
  [⟨pc,some (offset (stack s) 144,8),none⟩,⟨pc+2,none,none⟩,⟨pc+6,none,none⟩,
    ⟨pc+8,none,none⟩,⟨pc+10,none,none⟩] ++ loopEvents pc src (offset (conn s) i) k true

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

theorem saveLength (base : Address) (s : RAMMachine) (src : Address) (i : Nat) :
    (copyLog base s src i 48).length = 51 := by
  unfold copyLog
  rw [List.length_append,show 48 = 8*6 by decide,loopLength]
  rfl

theorem secretLength (base : Address) (s : RAMMachine) (src : Address) (i : Nat) :
    (copyLog base s src i 32).length = 37 := by
  unfold copyLog
  rw [List.length_append,show 32 = 8*4 by decide,loopLength]
  rfl

theorem preservedRegs (h : RegistersPreserved t u) :
    ∀ j < 13, savedGpr u j = savedGpr t j := by
  intro j hj
  rcases indices hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [savedGpr] <;> apply h <;> simp [CopyScratch]

theorem copyCall (e : Entry p base s perm) (g : Grants p base s perm)
    (h : ReadyCopy p base s t src i k ra) (site : CopySite s src i k ra)
    (al : (field (pointers base s) i ||| src) &&& 7#64 = 0) :
    ∃ u, ObservedReplay t (copyLog base s src i k) u ∧ AfterCopy p base s t u src i k ra := by
  have range : i+k ≤ 2024 ∧ 0 < k ∧ k < 2^64 ∧ Allowed i k := by
    unfold CopySite at site
    unfold Allowed
    omega
  obtain ⟨fit,pos,sz,ok⟩ := range
  let q := copyInput base s t src i
  have even := halfword_aligned_of_toNat _ (h.ret e)
  rw [h.linkEq] at even
  have eq : q.eight = true := by
    change (((field (pointers base s) i ||| src) &&& 7#64) == 0) = true
    rw [al];rfl
  have length : (q.remaining (view p t)).toNat = k := by
    change (mappedBytes (view p t) (offset (stack s) 144) 8).toNat = _
    rw [h.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sz]
  obtain ⟨ready,grants,placement⟩ := g.copy t h.available src i k ra site h.pc h.raEq h.dst h.fromAddr h.arg h.count
  obtain ⟨u,run,_,pc,_,snap,regs,z,reach,exitEq⟩ :=
    callObservedState q (view p t) p.physical (offset base ra) ready even grants placement
  have preserve : Preserved t u := by rw [exitEq];exact preserveExit reach _
  unfold Snapshot at snap
  rw [length] at snap
  have recent : Frame t u (extra p s) := by
    refine ⟨preserve.kept,?_⟩
    intro n hn
    apply snap.2
    intro j hj same
    apply hn
    exact .inr ⟨_,e.inputs.allow ok pos (inside (e.inputs.span fit pos).bound hj),same.symm⟩
  have copied : Copied (bottom s) 1984 (pointers base s) src i k (view p t).byteAt (view p u).byteAt := by
    constructor
    · apply Quic.ExpandLabel.collect_eq
      intro j hj
      have byte := congrArg (fun x : Option (BitVec 8) => x.getD 0) (snap.1 j hj)
      exact byte
    · intro a _ far
      apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
      apply snap.2
      intro j hj same
      have eq := g.copyUnique _ _ _ _ site j hj a (BitVec.eq_of_toNat_eq same.symm)
      apply far
      rw [← eq]
      exact inside (e.inputs.span fit pos).bound hj
  have saved := preservedRegs regs
  have sp := regs .x2 (by simp [CopyScratch])
  have r := h.resume e sp saved (preserve.init h.init) recent (copied.frame.framed e.inputs ok pos)
  unfold callEvents entryEvents at run
  rw [length,eq,if_pos rfl] at run
  exact ⟨u,run,r,pc,copied,saved⟩

#print axioms copyCall
end Quic.KeyUpdate.RISCV64
