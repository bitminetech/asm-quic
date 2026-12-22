import Proofs.QuicPeerIDOkRISCV64Return


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def computed (p : Placement) (s : RAMMachine) :=
  result (view p s).byteAt (tls s) (size p s) (idExtent p s)

structure Returned (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 272
  sp : HasWord t 2 (stack s)
  slots : Slots p s t
  answer : HasWord t 10 (computed p s)

structure Restoring (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (272+2 * i)
  sp : HasWord t 2 (stack s)
  slots : Slots p s t 13
  regs : ∀ j < i, HasWord t (number j) (snapshot s j)
  answer : HasWord t 10 (computed p s)

theorem Restoring.step (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Restoring p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl ⟨rfl,i,by omega,rfl⟩) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 272+2 * i+2 = 272+2 * (i+1) := by omega
  rw [pc,h.slots i hi] at path pos
  refine ⟨_,path,pos,h.sp.keep (Ne.symm (numSP hi)),h.slots,?_,h.answer.keep ?_⟩
  case refine_2 => rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro j hj
  by_cases hit : j = i
  · subst j
    apply wrote
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (h.regs _ (by omega)).keep (numNe (by omega) hi hit)

theorem restoreAll (e : Entry p base s perm) (h : Returned p base s t) (hi : i ≤ 13) :
    ∃ u, Path base t ((List.range i).map (loadEvent base (stack s))) u ∧ Restoring p base s u i := by
  induction i with
  | zero => exact ⟨t,.done _,h.pos,h.sp,h.slots,fun _ hj => (Nat.not_lt_zero _ hj).elim,h.answer⟩
  | succ i ih =>
    obtain ⟨r,path,f⟩ := ih (by omega)
    obtain ⟨u,more,g⟩ := f.step e (by omega)
    rw [List.range_succ,List.map_append]
    exact ⟨u,path.trans more,g⟩

def restoreLog (base sp : Address) :=
  (List.range 13).map (loadEvent base sp) ++ [quiet base 298,quiet base 300]

theorem restorePath (e : Entry p base s perm) (h : Returned p base s t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.regs.get? .x10 = some (computed p s) ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,f⟩ := restoreAll e h (Nat.le_refl 13)
  obtain ⟨p298,a300⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 368 site298
  have eq : stack s + sign_extend (m:=64) (368 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p298 a300
  have regs := fun i hi => carried a300 (f.regs i hi) (numSP hi)
  obtain ⟨p300,pc,frame⟩ := a300.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p298.trans p300),pc,?_,?_,?_,frame⟩
  · rw [e.sp]
    exact (written a300 (by decide)).jump (x:=offset base 302) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump
  · exact (carried a300 f.answer (by decide)).jump (x:=offset base 302) (y:=link s)

def exitLog (base : Address) (s : RAMMachine) :=
  [touch base 270 false (cursor s 352) 8] ++ restoreLog base (stack s)

theorem exitPath (e : Entry p base s perm) (h : Answered p base s t (computed p s)) :
    ∃ out, Path base t (exitLog base s) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.regs.get? .x10 = some (computed p s) ∧ Frame s out (writes p s) := by
  obtain ⟨q,a⟩ := h.fixed.pos.load8 e h.fixed.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    352 site270 (d:=slot s 44) rfl (.inl ⟨rfl,44,by decide,rfl⟩) (slotAligned e (by decide))
  have val := h.value
  unfold rd at val
  rw [seenStack (base:=base) h.fixed.sp 270 352 8 false (fun _ => rfl),val] at q
  rw [val] at a
  have f := h.fixed.other a (by decide) (by decide)
  obtain ⟨out,path,last⟩ := restorePath e ⟨a,f.sp,f.slots,written a (by decide)⟩
  exact ⟨out,q.trans path,last⟩

end Quic.PeerIDOk.RISCV64
