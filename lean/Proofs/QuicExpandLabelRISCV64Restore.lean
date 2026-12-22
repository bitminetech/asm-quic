import Proofs.QuicExpandLabelRISCV64Push


noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

structure Written (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 520
  sp : HasWord t 2 (stack s)
  status : HasWord t 10 (atByte (pointers s).dst (pointers s).length.toNat)
  slots : Slots p s t

structure Restoring (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (520+2 * i)
  sp : HasWord t 2 (stack s)
  status : HasWord t 10 (atByte (pointers s).dst (pointers s).length.toNat)
  slots : Slots p s t 13
  regs : ∀ j < i, HasWord t (number j) (snapshot s j)

theorem Restoring.step (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Restoring p base s u (i+1) ∧ u.mem = t.mem := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl (slotRange e (by omega))) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 520+2 * i+2 = 520+2 * (i+1) := by omega
  rw [pc,h.slots i hi] at path pos
  refine ⟨_,path,⟨pos,h.sp.keep (Ne.symm (numSP hi)),h.status.keep (by rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.slots,?_⟩,rfl⟩
  intro j hj
  by_cases hit : j = i
  · subst j
    apply wrote
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (h.regs _ (by omega)).keep (numNe (by omega) hi hit)

theorem restoreAll (e : Entry p base s perm) (h : Written p base s t) (hi : i ≤ 13) :
    ∃ u, Path base t ((List.range i).map (loadEvent base (stack s))) u ∧ Restoring p base s u i ∧ u.mem = t.mem := by
  induction i with
  | zero => exact ⟨t,.done _,⟨h.pos,h.sp,h.status,h.slots,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩,rfl⟩
  | succ i ih =>
    obtain ⟨r,path,f,m⟩ := ih (by omega)
    obtain ⟨u,more,g,keep⟩ := f.step e (by omega)
    rw [List.range_succ,List.map_append]
    exact ⟨u,path.trans more,g,keep.trans m⟩

def restoreLog (base sp : Address) :=
  (List.range 13).map (loadEvent base sp) ++ [quiet base 546,quiet base 550]

theorem restorePath (e : Entry p base s perm) (h : Written p base s t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.regs.get? .x10 = some (atByte (pointers s).dst (pointers s).length.toNat) ∧ out.mem = t.mem ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,f,m⟩ := restoreAll e h (Nat.le_refl 13)
  obtain ⟨p546,a550⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 592 site546
  have eq : stack s + sign_extend (m:=64) (592 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p546 a550
  have regs := fun i hi => carried a550 (f.regs i hi) (numSP hi)
  obtain ⟨p550,pc,frame⟩ := a550.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p546.trans p550),pc,?_,?_,?_,?_,frame⟩
  · rw [e.sp]
    exact (written a550 (by decide)).jump (x:=offset base 552) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump
  · exact (carried a550 f.status (by decide)).jump (x:=offset base 552) (y:=link s)
  · exact m

end Quic.ExpandLabel.RISCV64
