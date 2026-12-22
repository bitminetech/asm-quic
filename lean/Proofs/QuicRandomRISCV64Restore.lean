import Proofs.QuicRandomRISCV64Head


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z : RAMMachine} {i k : Nat} {v x y : Address}

structure Written (p : Placement) (base : Address) (s z t : RAMMachine) : Prop where
  pos : At p base s t 188
  sp : HasWord t 2 (stack s)
  slots : Slots p s t
  mem : t.mem = z.mem

structure Restoring (p : Placement) (base : Address) (s z t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (188+2 * i)
  sp : HasWord t 2 (stack s)
  slots : Slots p s t 13
  regs : ∀ j < i, HasWord t (number j) (snapshot s j)
  mem : t.mem = z.mem

theorem Restoring.step (h : Restoring p base s z t i) (e : Entry p base s perm) (hi : i < 13) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Restoring p base s z u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl ⟨rfl,i,by omega,rfl⟩) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 188+2 * i+2 = 188+2 * (i+1) := by omega
  rw [pc,h.slots i hi] at path pos
  refine ⟨_,path,pos,h.sp.keep (Ne.symm (numSP hi)),h.slots,?_,h.mem⟩
  intro j hj
  by_cases hit : j = i
  · subst j
    apply wrote
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (h.regs _ (by omega)).keep (numNe (by omega) hi hit)

theorem restoreAll (e : Entry p base s perm) (h : Written p base s z t) (hi : i ≤ 13) :
    ∃ u, Path base t ((List.range i).map (loadEvent base (stack s))) u ∧ Restoring p base s z u i := by
  induction i with
  | zero => exact ⟨t,.done _,h.pos,h.sp,h.slots,fun _ hj => (Nat.not_lt_zero _ hj).elim,h.mem⟩
  | succ i ih =>
    obtain ⟨r,path,f⟩ := ih (by omega)
    obtain ⟨u,more,g⟩ := f.step e (by omega)
    rw [List.range_succ,List.map_append]
    exact ⟨u,path.trans more,g⟩

def restoreLog (base sp : Address) :=
  (List.range 13).map (loadEvent base sp) ++ [quiet base 214,quiet base 216]

theorem restorePath (e : Entry p base s perm) (h : Written p base s z t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.mem = z.mem ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,f⟩ := restoreAll e h (Nat.le_refl 13)
  obtain ⟨p214,a216⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 224 site214
  have eq : stack s + sign_extend (m:=64) (224 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p214 a216
  have regs := fun i hi => carried a216 (f.regs i hi) (numSP hi)
  obtain ⟨p216,pc,frame⟩ := a216.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p214.trans p216),pc,?_,?_,f.mem,frame⟩
  · rw [e.sp]
    exact (written a216 (by decide)).jump (x:=offset base 218) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump

end Quic.Random.RISCV64
