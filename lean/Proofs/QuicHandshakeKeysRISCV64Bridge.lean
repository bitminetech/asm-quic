import Expected.QuicHandshakeKeysRISCV64Invoke
import Proofs.QuicHkdfExtractRISCV64Equal
import Proofs.QuicDeriveKeysRISCV64Bridge
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Crypto.HKDFSHA256.RISCV64 (extract)
open Native (Match)
variable {c d : CPU}

open Crypto.HKDFSHA256.RISCV64 (events)

theorem Restoring.stepInitialized (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) (init : Native.Initialized t) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Restoring p base s u (i+1) ∧ u.mem = t.mem ∧ Native.Initialized u := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl (slotGrant e (by omega))) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 270+2 * i+2 = 270+2 * (i+1) := by omega
  rw [pc,h.slots i hi] at path pos
  refine ⟨_,path,⟨pos,h.sp.keep (Ne.symm (numSP hi)),h.status.keep (by rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),h.slots,?_⟩,rfl,initializedSet init⟩
  intro j hj
  by_cases hit : j = i
  · subst j
    apply wrote
    rcases indices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (h.regs _ (by omega)).keep (numNe (by omega) hi hit)

theorem restoreInitialized (e : Entry p base s perm) (h : Written p base s t) (hi : i ≤ 13) (init : Native.Initialized t) :
    ∃ u, Path base t ((List.range i).map (loadEvent base (stack s))) u ∧ Restoring p base s u i ∧ u.mem = t.mem ∧ Native.Initialized u := by
  induction i with
  | zero => exact ⟨t,.done _,⟨h.pos,h.sp,h.status,h.slots,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩,rfl,init⟩
  | succ i ih =>
    obtain ⟨r,path,f,m,ir⟩ := ih (by omega)
    obtain ⟨u,more,g,keep,iu⟩ := f.stepInitialized e (by omega) ir
    rw [List.range_succ,List.map_append]
    exact ⟨u,path.trans more,g,keep.trans m,iu⟩

theorem restoreWithInit (e : Entry p base s perm) (h : Written p base s t) (init : Native.Initialized t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.regs.get? .x10 = some 0 ∧ out.mem = t.mem ∧ Frame s out (writes p s) ∧ Native.Initialized out := by
  obtain ⟨r,path,f,m,ir⟩ := restoreInitialized e h (Nat.le_refl 13) init
  obtain ⟨p296,a298⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 400 site296
  have eq : stack s + sign_extend (m:=64) (400 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p296 a298
  have regs := fun i hi => carried a298 (f.regs i hi) (numSP hi)
  obtain ⟨p298,pc,frame⟩ := a298.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p296.trans p298),pc,?_,?_,?_,?_,frame,?_⟩
  · rw [e.sp]
    exact (written a298 (by decide)).jump (x:=offset base 300) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump
  · exact (carried a298 f.status (by decide)).jump (x:=offset base 300) (y:=link s)
  · exact m
  · exact Native.initialized_put (Native.initialized_put (Native.initialized_put (initializedSet ir) _ _) _ _) _ _

theorem completeInitialized (e : Entry p base s perm) (before : Path base s (startLog base s) t)
    (g : Entered p base s t) :
    ∃ xs, Inner (hmacPC base) (cpu p base t perm) (salt p s) (ikm p s) xs ∧
      ∃ out, RunTo p base s out perm (transcript p base s t perm xs) ∧ Native.Initialized out := by
  have lease := e.lease _ g.frame
  obtain ⟨d,xs,u,body,matchOut,_,grants,run,inner,bound,eff⟩ :=
    child lease.environment lease.fetch (matched g) (loaded e g) (ready e g)
  obtain ⟨done,result⟩ := writtenBack e g matchOut run inner eff
  obtain ⟨out,after,pc,sp,saved,status,mem,frame,init⟩ := restoreWithInit e done (Quic.ExpandLabel.RISCV64.initializedAfter matchOut.regs)
  refine ⟨xs,inner,out,⟨t,u,before,body,grants,after,⟨pc,sp,saved,status,frame,?_,
    fun _ m n => protectedByte e frame m n⟩,startLength _ _,bound,rfl⟩,init⟩
  intro i
  refine (result i).trans (congrArg (fun v => some (UInt8.ofBitVec v)) ?_)
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  exact congrArg (fun m => m[(p.physical (atByte (pointers s).dst i.val)).toNat]?) mem.symm

theorem equalInitialized (p : Placement) (base : Address) :
    ∀ s t l r, Entry p base s l → Entry p base t r → Public p s t →
      ∃ log, (∃ out, RunTo p base s out l log ∧ Native.Initialized out) ∧
        (∃ out, RunTo p base t out r log ∧ Native.Initialized out) := by
  intro s t l r e f pub
  obtain ⟨a,head,g⟩ := start e
  obtain ⟨b,other,h⟩ := start f
  obtain ⟨xs,first,left⟩ := completeInitialized e head g
  obtain ⟨ys,second,right⟩ := completeInitialized f other h
  have together : transcript p base s a l xs = transcript p base t b r ys := by
    have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
    have dst : (pointers t).dst = (pointers s).dst := (congrArg Inputs.dst pub.2.1).symm
    have prep := ready f h
    rw [low,dst] at prep
    have link := (reg1Eq g (matched (perm:=l) g)).trans (reg1Eq h (matched (perm:=r) h)).symm
    have eq := public_log (ready e g) prep link first second
    unfold transcript stack
    rw [startPublic pub,eq,pub.1]
  exact ⟨_,left,together.symm ▸ right⟩

#print axioms equalInitialized
end Quic.HkdfExtract.RISCV64
