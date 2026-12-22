import Proofs.QuicReseedRISCV64Middle


noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {i k : Nat} {v x y : Address}

structure Written (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 102
  sp : HasWord t 2 (stack s)
  slots : Slots p s t
  effect : Updated (view p s).byteAt (view p t).byteAt (key s) (entropy s)

theorem resumed {body} (e : Entry p base s perm) (g : Entered p base s t) (h : HashRun p base s t body u) :
    Written p base s u := by
  obtain ⟨_,_,pc,sp,out,frame⟩ := h
  refine ⟨⟨pc,g.frame.1.trans frame.1,?_⟩,sp,?_,out⟩
  · intro i hi
    exact (frame.2 _ (fun h => hi (.inr h))).trans (g.frame.2 _ (fun h => hi (.inl h)))
  · intro i hi
    refine Eq.trans ?_ (g.slots _ hi)
    apply mapped_agrees
    intro j hj
    apply view_agrees frame
    unfold slot
    rw [addOffset]
    exact e.outerSep _ (by omega)

theorem HasWord.jump (h : HasWord t k v) : HasWord (jumped t x y) k v := by
  simpa only [HasWord,jumped,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ (noNext k)] using h

structure Restoring (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (102+2 * i)
  sp : HasWord t 2 (stack s)
  slots : Slots p s t 13
  regs : ∀ j < i, HasWord t (number j) (snapshot s j)
  effect : Updated (view p s).byteAt (view p t).byteAt (key s) (entropy s)

theorem Restoring.step (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Restoring p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl ⟨rfl,i,by omega,rfl⟩) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 102+2 * i+2 = 102+2 * (i+1) := by omega
  rw [pc,h.slots i hi] at path pos
  refine ⟨_,path,pos,h.sp.keep (Ne.symm (numSP hi)),h.slots,?_,h.effect⟩
  intro j hj
  by_cases hit : j = i
  · subst j
    apply wrote
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (h.regs _ (by omega)).keep (numNe (by omega) hi hit)

theorem restoreAll (e : Entry p base s perm) (h : Written p base s t) (hi : i ≤ 13) :
    ∃ u, Path base t ((List.range i).map (loadEvent base (stack s))) u ∧ Restoring p base s u i := by
  induction i with
  | zero => exact ⟨t,.done _,h.pos,h.sp,h.slots,fun _ hj => (Nat.not_lt_zero _ hj).elim,h.effect⟩
  | succ i ih =>
    obtain ⟨r,path,f⟩ := ih (by omega)
    obtain ⟨u,more,g⟩ := f.step e (by omega)
    rw [List.range_succ,List.map_append]
    exact ⟨u,path.trans more,g⟩

def restoreLog (base sp : Address) :=
  (List.range 13).map (loadEvent base sp) ++ [quiet base 128,quiet base 130]

theorem restorePath (e : Entry p base s perm) (h : Written p base s t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      Updated (view p s).byteAt (view p out).byteAt (key s) (entropy s) ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,f⟩ := restoreAll e h (Nat.le_refl 13)
  obtain ⟨p128,a130⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 208 site128
  have eq : stack s + sign_extend (m:=64) (208 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p128 a130
  have regs := fun i hi => carried a130 (f.regs i hi) (numSP hi)
  obtain ⟨p130,pc,frame⟩ := a130.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p128.trans p130),pc,?_,?_,f.effect,frame⟩
  · rw [e.sp]
    exact (written a130 (by decide)).jump (x:=offset base 132) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump

end Quic.Reseed.RISCV64
