import Expected.QuicDeriveSecretRISCV64Api
import Proofs.QuicExpandLabelRISCV64Equal
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Quic.HkdfExtract.RISCV64 (Loaded)
local notation "expandRoutine" => Crypto.HKDFSHA256.RISCV64.expand
open Native (Match)
variable {c d : CPU}


theorem Restoring.stepInitialized (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) (init : Native.Initialized t) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Restoring p base s u (i+1) ∧ u.mem = t.mem ∧ Native.Initialized u := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (.inl (slotRange e (by omega))) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 520+2 * i+2 = 520+2 * (i+1) := by omega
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
      out.regs.get? .x10 = some (atByte (pointers s).dst (pointers s).length.toNat) ∧ out.mem = t.mem ∧ Frame s out (writes p s) ∧ Native.Initialized out := by
  obtain ⟨r,path,f,m,ir⟩ := restoreInitialized e h (Nat.le_refl 13) init
  obtain ⟨p546,a550⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 592 site546
  have eq : stack s + sign_extend (m:=64) (592 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p546 a550
  have regs := fun i hi => carried a550 (f.regs i hi) (numSP hi)
  obtain ⟨p550,pc,frame⟩ := a550.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p546.trans p550),pc,?_,?_,?_,?_,frame,?_⟩
  · rw [e.sp]
    exact (written a550 (by decide)).jump (x:=offset base 552) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump
  · exact (carried a550 f.status (by decide)).jump (x:=offset base 552) (y:=link s)
  · exact m
  · exact Native.initialized_put (Native.initialized_put (Native.initialized_put (initializedSet ir) _ _) _ _) _ _

theorem endedInitialized (e : Entry p base s perm) (g : Entered p base s t)
    {xs : List (List Access)}
    (r : Returned (scope p base s t perm) (bottom s) (cpu p base t perm) (parameters p s) t u xs d) :
    ∃ out, Path base u (endLog base s) out ∧ Exit p s out ∧ Native.Initialized out := by
  obtain ⟨site,h⟩ := resume e g r
  obtain ⟨v,q,args,same⟩ := endArgs e site h
  obtain ⟨w,l,copied⟩ := copy e (.inr (.inr (.inr rfl))) (outbound e) args
  have last := copied.last
  rw [outCursor] at last
  have written : Written p base s w := ⟨copied.pos,copied.held.sp,last,copied.held.slots⟩
  obtain ⟨out,pop,pc,sp,regs,status,mem,frame,init⟩ := restoreWithInit e written copied.held.init
  refine ⟨out,q.trans (l.trans pop),⟨pc,sp,regs,status,frame,?_,fun _ off dst => protectedByte e frame off dst⟩,init⟩
  intro i hi
  have hit := copied.bytes i hi
  rw [outCursor,same,offsetPlus] at hit
  have src : offset (stack s) (512+ i) = atByte (bottom s) (1440+ i) := by
    rw [show 1440+ i = 928+(512+ i) by omega,← plus,stackAt];rfl
  rw [src] at hit
  have eq : view p out = view p w := by unfold view;rw [mem]
  rw [eq]
  exact (r.effect.result i hi).trans (congrArg (fun b => some (UInt8.ofBitVec b))
    (hit.trans (r.view.mirror _)).symm)

theorem completeInitialized (e : Entry p base s perm) (before : Path base s (startLog base s) t)
    (g : Entered p base s t) {xs : List (List Access)}
    (r : Returned (scope p base s t perm) (bottom s) (cpu p base t perm) (parameters p s) t u xs d)
    (bound : xs.length ≤ 90000) :
    ∃ out, RunTo p base s out perm (transcript base s xs) ∧ Native.Initialized out := by
  obtain ⟨out,after,post,init⟩ := endedInitialized e g r
  exact ⟨out,⟨t,u,before,r.run,r.grants,after,post,startLength e,bound,endLength e⟩,init⟩

theorem equalInitialized (p : Placement) (base : Address) :
    ∀ s t l r, Entry p base s l → Entry p base t r → Public p s t →
      ∃ log, (∃ out, RunTo p base s out l log ∧ Native.Initialized out) ∧
        (∃ out, RunTo p base t out r log ∧ Native.Initialized out) := by
  intro s t l r e f pub
  obtain ⟨a,head,g⟩ := start e
  obtain ⟨b,other,h⟩ := start f
  have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
  have same : SameSize (parameters p s) (parameters p t) := by
    unfold parameters
    rw [pub.2.1];exact equal_size _ _ _
  have left := e.lease a g.frame
  have right := f.lease b h.frame
  have prep := ready f h
  rw [low] at prep
  have link := (reg1Eq g (matched (perm:=l) g)).trans (reg1Eq h (matched (perm:=r) h)).symm
  obtain ⟨c,d,xs,u,v,one,two,bound⟩ := sail left.environment left.fetch (matched g) (loaded e g)
    right.environment right.fetch (matched h) (loaded f h) (ready e g) prep same link
  rw [← low] at two
  exact ⟨_,completeInitialized e head g one bound,(publicLog (base:=base) pub xs).symm ▸ completeInitialized f other h two bound⟩

#print axioms equalInitialized
end Quic.ExpandLabel.RISCV64
