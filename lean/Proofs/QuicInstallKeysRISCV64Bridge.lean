import Proofs.QuicDeriveKeysRISCV64Equal
import Expected.QuicInstallKeysRISCV64Outcome
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Part} {done : List UInt8}


variable {i : Nat}

theorem Restoring.advanceInitialized (h : Restoring p base s t i) (e : Entry p base s perm) (hi : i < 13) (init : Native.Initialized t) :
    ∃ u, Path base t [loadEvent base (stack s) i] u ∧ Native.Initialized u ∧ Restoring p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) _ (numValid hi) _
    (loadSite hi) (slotOffset s hi) (slotGrant s hi) (slotAligned e (by omega))
  rw [loadObs base h.sp hi] at path
  have pc : 112+2 * i+2 = 112+2 * (i+1) := by omega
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
      out.regs.get? .x10 = some (dstPtr s + 48) ∧
      Post (bottom s) 1632 (pointers base s) (view p s).byteAt (view p out).byteAt ∧ Frame s out (writes p s) := by
  obtain ⟨r,path,ir,f⟩ := restoreInitialized e h (Nat.le_refl 13) init
  obtain ⟨p138,a140⟩ := f.pos.addi e f.sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) 112 site138
  have eq : stack s + sign_extend (m:=64) (112 : BitVec 12) = stackPointer s :=
    BitVec.sub_add_cancel _ _
  rw [eq] at p138 a140
  have regs := fun i hi => carried a140 (f.regs i hi) (numSP hi)
  obtain ⟨p140,pc,frame⟩ := a140.ret e (regs 0 (by decide))
  refine ⟨_,path.trans (p138.trans p140),?_,pc,?_,?_,?_,f.effect,frame⟩
  · repeat apply Native.initialized_put
    exact ir
  · rw [e.sp]
    exact (written a140 (by decide)).jump (x:=offset base 142) (y:=link s)
  · intro i hi
    rw [initializedSaved e.initialized hi]
    exact (hasSaved hi).mp (regs i hi).jump

  · exact (carried a140 f.result (by decide)).jump (x:=offset base 142) (y:=link s)


def Sustained (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ out, RunTo p base s out perm log ∧ Native.Initialized out

theorem sustain (e : Entry p base s perm) {x y z} {a b c d f m : RAMMachine}
    (pre : Path base s (prefixLog base (stack s)) a)
    (head : Path base a (keyLog base) t)
    (key : Call p base t b perm x) (middle : Path base b (ivLog base) c)
    (iv : Call p base c d perm y) (pad : Path base d (padLog base (dstPtr s)) m)
    (last : Path base m (hpLog base) f)
    (hp : Call p base f u perm z)
    (h : Returned p base s u .hp (next p base s (padded p base s) .hp)) :
    Sustained p base s perm (trace base (stack s) (dstPtr s) x y z) := by
  have w : Written p base s u := by
    refine ⟨h.pos,h.sp,h.slots,?_,?_⟩
    · have r := h.result
      rw [Quic.HkdfExtract.plus] at r
      exact r
    · simpa only [next,padded,second,first,List.nil_append,Post,reference] using h.progress
  obtain ⟨out,path,init,post⟩ := restoreLive e w h.init
  exact ⟨out,⟨t,b,c,d,f,u,pre.trans head,rfl,key,middle,rfl,iv,pad.trans last,rfl,hp,path,rfl,post⟩,init⟩

theorem equalSustained (base : Address) : ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public s t →
    ∃ log, Sustained p base s ra log ∧ Sustained p base t rb log := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨sa,pre,ka⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨sb,pre',kb⟩ := pushAll f (Nat.le_refl 13)
  obtain ⟨a,head,r⟩ := keyPath e ka
  obtain ⟨b,head',r'⟩ := keyPath f kb
  obtain ⟨key,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  obtain ⟨u,mid,q⟩ := ivPath e h.toHeld h.pos
  obtain ⟨v,mid',q'⟩ := ivPath f h'.toHeld h'.pos
  obtain ⟨iv,l,m,ia,ib,i,i'⟩ := pair e f g j pub q q' firstSize firstSize
  obtain ⟨_,pad,held,loc⟩ := padPath e i secondSize
  obtain ⟨_,pad',held',loc'⟩ := padPath f i' secondSize
  obtain ⟨o,last,k⟩ := hpPath e held loc
  obtain ⟨o',last',k'⟩ := hpPath f held' loc'
  obtain ⟨hp,x,y,ha,hb,z,z'⟩ := pair e f g j pub k k' paddedSize paddedSize
  refine ⟨_,sustain e pre head ca mid ia pad last ha z,?_⟩
  have sp : stack s = stack t := congrArg (fun x => x-112) pub.1
  rw [sp,pub.2.2.1]
  exact sustain f pre' head' cb mid' ib pad' last' hb z'

#print axioms equalSustained
end Quic.DeriveKeys.RISCV64
