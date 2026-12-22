import Proofs.QuicDeriveSecretRISCV64Equal
import Expected.QuicAppKeysRISCV64Invoke
import Proofs.QuicDeriveKeysRISCV64Bridge
noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {i : Nat}

theorem Restoring.advanceInitialized (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) (init : Native.Initialized t) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Native.Initialized u ∧ Restoring p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) ⟨rfl,i,by omega,rfl⟩ (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 66+2 * i+2 = 66+2 * (i+1) := by omega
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
      out.regs.get? .x10 = some ((pointers s).dst + 32) ∧
      Post (bottom s) 1632 (pointers s) (count p s) (view p s).byteAt (view p out).byteAt ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,ir,f⟩ := restoreInitialized e h (Nat.le_refl 13) init
  obtain ⟨p92,a94⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 112 site92
  have eq : stack s + sign_extend (m:=64) (112 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p92 a94
  have regs := fun i hi => carried a94 (f.regs i hi) (numSP hi)
  obtain ⟨p94,pc,frame⟩ := a94.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p92.trans p94),?_,pc,?_,?_,?_,f.effect,frame⟩
  · repeat apply Native.initialized_put
    exact ir
  · rw [e.sp]
    exact (written a94 (by decide)).jump (x:=offset base 96) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump

  · exact (carried a94 f.result (by decide)).jump (x:=offset base 96) (y:=link s)

def Sustained (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ out, RunTo p base s out perm log ∧ Native.Initialized out

theorem sustain (e : Entry p base s perm) (g : Grants p base s perm)
    (path : Path base s (prefixLog base (stack s)) t) (h : Entered p base s t)
    {pre body post} {v w : RAMMachine} {log}
    (first : Quic.MessageHash.RISCV64.RunTo p (hashPC base) t u pre body post)
    (mid : Path base u (setupLog base) v) (r : Ready p base s u v)
    (done : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) v w perm log) (iw : Native.Initialized w) :
    Sustained p base s perm (trace base (stack s) pre body post log) := by
  have z := r.endCall e (resumed e h first) done
  obtain ⟨out,last,io,final⟩ := restoreLive e z iw
  exact ⟨out,⟨t,u,v,w,path,rfl,h.hashEntry e,h.countEq e,first,mid,rfl,r.entry e g,done,last,rfl,final⟩,io⟩

theorem equalSustained (base : Address) : ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Sustained p base s ra log ∧ Sustained p base t rb log := by
  rintro p s t ra rb ⟨e,c⟩ ⟨f,d⟩ pub
  obtain ⟨a,q,h⟩ := enter e
  obtain ⟨b,w,g⟩ := enter f
  have sp : stack s = stack t := congrArg (fun x => x-112) pub.1
  have publicRegs : PublicEquivalent a b := by
    unfold PublicEquivalent
    rw [h.pc,g.pc,h.spEq,g.spEq,sp,h.tlsEq,g.tlsEq,pub.2.1,h.linkEq,g.linkEq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨pre,body,post,x,y,i,j,left,right⟩ := Native.equalInitialized (hashPC base) p a b ra rb
    (h.hashEntry e) (g.hashEntry f) publicRegs ((h.countEq e).trans (pub.2.2.2.1.trans (g.countEq f).symm))
  obtain ⟨l,m,r⟩ := setup e (resumed e h left) i
  obtain ⟨k,n,z⟩ := setup f (resumed f g right) j
  obtain ⟨log,⟨v1,o1,i1⟩,⟨v2,o2,i2⟩⟩ := Quic.ExpandLabel.RISCV64.equalInitialized p (expandPC base) l k ra rb (r.entry e c) (z.entry f d) (r.visible z pub)
  refine ⟨_,sustain e c q h left m r o1 i1,?_⟩
  rw [sp]
  exact sustain f d w g right n z o2 i2

#print axioms equalSustained
end Quic.DeriveSecret.RISCV64
