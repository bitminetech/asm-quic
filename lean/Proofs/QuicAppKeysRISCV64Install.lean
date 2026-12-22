import Proofs.QuicInstallKeysRISCV64Equal
import Expected.QuicAppKeysRISCV64Invoke
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


attribute [local irreducible] material Quic.DeriveKeys.reference

variable {i : Nat}

theorem Restoring.advanceInitialized (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) (init : Native.Initialized t) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Native.Initialized u ∧ Restoring p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl (slotGrant s hi)) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 90+2 * i+2 = 90+2 * (i+1) := by omega
  rw [pc,h.slots i hi] at path pos
  refine ⟨_,path,?_,pos,h.sp.keep (Ne.symm (numSP hi)),h.slots,?_,h.result.keep (Ne.symm (numResult hi)),h.effect⟩
  · apply Native.initialized_put
    apply Native.initialized_put
    exact Native.initialized_put init _ _
  intro j hj
  by_cases hit : j = i
  · subst j
    apply wrote
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (h.regs _ (by omega)).keep (numNe (by omega) hi hit)

theorem restoreInitialized (e : Entry p base s perm) (h : Written p base s t) (hi : i ≤ 13) (init : Native.Initialized t) :
    ∃ u, Path base t ((List.range i).map (loadEvent base (stack s))) u ∧ Native.Initialized u ∧ Restoring p base s u i := by
  induction i with
  | zero => exact ⟨t,.done _,init,h.pos,h.sp,h.slots,fun _ hj => (Nat.not_lt_zero _ hj).elim,h.result,h.effect⟩
  | succ i ih =>
    obtain ⟨r,path,ir,f⟩ := ih (by omega)
    obtain ⟨u,more,iu,g⟩ := f.advanceInitialized e (by omega) ir
    rw [List.range_succ,List.map_append]
    exact ⟨u,path.trans more,iu,g⟩


theorem restoreLive (e : Entry p base s perm) (h : Written p base s t) (init : Native.Initialized t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧ Native.Initialized out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.regs.get? .x10 = some (flagsAt s + 368) ∧
      Post (bottom s) 1744 (pointers base s) (view p s).byteAt (view p out).byteAt ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,ir,f⟩ := restoreInitialized e h (Nat.le_refl 13) init
  obtain ⟨p116,a118⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 112 site116
  have eq : stack s + sign_extend (m:=64) (112 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p116 a118
  have regs := fun i hi => carried a118 (f.regs i hi) (numSP hi)
  obtain ⟨p118,pc,frame⟩ := a118.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p116.trans p118),?_,pc,?_,?_,?_,f.effect,frame⟩
  · repeat apply Native.initialized_put
    exact ir
  · rw [e.sp]
    exact (written a118 (by decide)).jump (x:=offset base 120) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump

  · exact (carried a118 f.result (by decide)).jump (x:=offset base 120) (y:=link s)
theorem flagLive (e : Entry p base s perm)
    (h : Returned p base s t .tx (reference (input (pointers base s) (view p s).byteAt)).keys) :
    ∃ u, Path base t (flagLog base (flagsAt s)) u ∧ Native.Initialized u ∧ Written p base s u := by
  have ok : writeAt s (flagsAt s) 8 := .inr ⟨rfl,rfl⟩
  have addr : flagsAt s + sign_extend (m:=64) (0 : BitVec 12) = flagsAt s := BitVec.add_zero _
  have loc : At p base s t 78 := h.pos
  obtain ⟨p1,a1⟩ := loc.load8 e h.space (.inr (valid 19 (by decide))) 5 (valid 5 (by decide))
    0 site78 addr (.inl ok) e.flagsAlign
  let val := mappedBytes (view p t) (flagsAt s) 8
  let t1 := set t (offset base 82) 5 val
  obtain ⟨p2,a2⟩ := a1.ori e (written a1 (by decide)) (valid 5 (by decide)) 3 site82
  let t2 := set t1 (offset base 86) 5 (val ||| 3)
  have ptr : HasWord t2 19 (flagsAt s) := (h.space.keep (by decide)).keep (by decide)
  obtain ⟨p3,a3⟩ := a2.store8 e ptr (written a2 (by decide))
    (.inr (valid 19 (by decide))) (.inr (valid 5 (by decide))) 0 site86 addr ok e.flagsAlign
  let u := store p t2 (offset base 90) (flagsAt s) 8 (val ||| 3)
  have events : [observe (offset base 78) 78 t] ++
      ([observe (offset base 82) 82 t1] ++ [observe (offset base 86) 86 t2]) =
      flagLog base (flagsAt s) := by
    have same := (reg19 ptr).trans (reg19 h.space).symm
    simp only [observe,flagLog,same,reg19 h.space,BitVec.add_zero]
    <;> rfl
  refine ⟨u,?_,?_,a3,((h.sp.keep (by decide)).keep (by decide)).stored,?_,?_,?_⟩
  · rw [← events]
    exact p1.trans (p2.trans p3)
  · apply initializedStore
    repeat apply Native.initialized_put
    exact h.init
  · intro i hi
    refine Eq.trans ?_ (h.slots i hi)
    apply mapped_agrees
    intro j hj
    apply outside e ok
    intro l hl eq
    rw [slot,addOffset] at eq
    apply e.expandSep (8 * i+j) (by omega)
    rw [eq]
    exact .inr (.inr ⟨l,hl,rfl⟩)
  · have ret := h.result
    change HasWord t 10 (flagsAt s + 320 + 48) at ret
    rw [BitVec.add_assoc] at ret
    exact ((ret.keep (by decide)).keep (by decide)).stored
  · apply finish e.inputs h.progress
    · rw [← wordRead,← wordRead]
      exact storedWord e ok _
    · intro x far
      apply outside e ok
      rintro i hi rfl
      have bound : (flagsAt s).toNat + 8 ≤ 2^64 := by
        have full : (flagsAt s).toNat + 496 ≤ 2^64 := e.inputs.space.bound
        omega
      exact far (Quic.HkdfExtract.inside bound hi)

def Sustained (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ out, RunTo p base s out perm log ∧ Native.Initialized out

theorem sustain (e : Entry p base s perm) {x y} {b c : RAMMachine}
    (head : Path base s (initialLog base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt)) t)
    (rx : Call p base t b perm x) (middle : Path base b (txLog base) c)
    (tx : Call p base c u perm y)
    (h : Returned p base s u .tx done) (eq : done = (reference (input (pointers base s) (view p s).byteAt)).keys) :
    Sustained p base s perm (trace base (stack s) (roleAt s) (role (pointers 0 s) (view p s).byteAt) (flagsAt s) x y) := by
  subst done
  obtain ⟨_,path,init,ready⟩ := flagLive e h
  obtain ⟨out,last,io,post⟩ := restoreLive e ready init
  exact ⟨out,⟨t,b,c,u,head,initialBound _ _ _ _,rx,middle,rfl,tx,path.trans last,rfl,post⟩,io⟩

theorem equalSustained (base : Address) : ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Sustained p base s ra log ∧ Sustained p base t rb log := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := initialPath e
  obtain ⟨b,head',r'⟩ := initialPath f
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  obtain ⟨u,mid,q⟩ := txPath e h.toHeld h.pos
  obtain ⟨v,mid',q'⟩ := txPath f h'.toHeld h'.pos
  obtain ⟨tx,l,m,ia,ib,i,i'⟩ := pair e f g j pub q q' enough enough
  refine ⟨_,sustain e head ca mid ia i (finished p base s),?_⟩
  obtain ⟨sp,owner,index,left,right,_,value⟩ := pub
  have same : pointers 0 s = pointers 0 t := by simp only [pointers,owner,index,left,right]
  have loc : flagsAt s = flagsAt t := congrArg record same
  rw [loc,value,stack,sp,roleAt,owner]
  exact sustain f head' cb mid' ib i' (finished p base t)

#print axioms equalSustained
end Quic.InstallKeys.RISCV64
