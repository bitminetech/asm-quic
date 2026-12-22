import Proofs.QuicNextRxKeysRISCV64Extra
import Proofs.QuicNextRxKeysMemory

noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

structure Written (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 104
  sp : HasWord t 2 (stack s)
  slots : Slots p s t 13
  result : HasWord t 10 (dstAt s + 48)
  effect : Post (bottom s) 1824 (pointers base s) (view p s).byteAt (view p t).byteAt

variable {next v x : Address} {j k off' : Nat}
theorem written (_pos : At p base s (set t next k v) off') (nz : k ≠ 0) :
    HasWord (set t next k v) k v := wrote _ _ _ _ nz

theorem carried (_pos : At p base s (set t next k v) off') (h : HasWord t j x)
    (ne : xreg j ≠ xreg k) :
    HasWord (set t next k v) j x := h.keep ne

theorem numResult {i : Nat} (hi : i < 13) : xreg (number i) ≠ xreg 10 := by
  rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

variable {i : Nat}

structure Restoring (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (104+2 * i)
  sp : HasWord t 2 (stack s)
  slots : Slots p s t 13
  regs : ∀ j < i, HasWord t (number j) (snapshot s j)
  result : HasWord t 10 (dstAt s + 48)
  effect : Post (bottom s) 1824 (pointers base s) (view p s).byteAt (view p t).byteAt

theorem Restoring.step (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Restoring p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl (slotGrant s hi)) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 104+2 * i+2 = 104+2 * (i+1) := by omega
  rw [pc,h.slots i hi] at path pos
  refine ⟨_,path,pos,h.sp.keep (Ne.symm (numSP hi)),h.slots,?_,h.result.keep (Ne.symm (numResult hi)),h.effect⟩
  intro j hj
  by_cases hit : j = i
  · subst j
    apply wrote
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (h.regs _ (by omega)).keep (numNe (by omega) hi hit)

theorem restoreAll (e : Entry p base s perm) (h : Written p base s t) (hi : i ≤ 13) :
    ∃ u, Path base t ((List.range i).map (loadEvent base (stack s))) u ∧ Restoring p base s u i := by
  induction i with
  | zero => exact ⟨t,.done _,h.pos,h.sp,h.slots,fun _ hj => (Nat.not_lt_zero _ hj).elim,h.result,h.effect⟩
  | succ i ih =>
    obtain ⟨r,path,f⟩ := ih (by omega)
    obtain ⟨u,more,g⟩ := f.step e (by omega)
    rw [List.range_succ,List.map_append]
    exact ⟨u,path.trans more,g⟩

def restoreLog (base sp : Address) :=
  (List.range 13).map (loadEvent base sp) ++ [quiet base 130,quiet base 132]

theorem restorePath (e : Entry p base s perm) (h : Written p base s t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.regs.get? .x10 = some (dstAt s + 48) ∧
      Post (bottom s) 1824 (pointers base s) (view p s).byteAt (view p out).byteAt ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,f⟩ := restoreAll e h (Nat.le_refl 13)
  obtain ⟨p130,a132⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 192 site130
  have eq : stack s + sign_extend (m:=64) (192 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p130 a132
  have regs := fun i hi => carried a132 (f.regs i hi) (numSP hi)
  obtain ⟨p132,pc,frame⟩ := a132.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p130.trans p132),pc,?_,?_,?_,f.effect,frame⟩
  · rw [e.sp]
    exact (written a132 (by decide)).jump (x:=offset base 134) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump

  · exact (carried a132 f.result (by decide)).jump (x:=offset base 134) (y:=link s)

end Quic.NextRxKeys.RISCV64
