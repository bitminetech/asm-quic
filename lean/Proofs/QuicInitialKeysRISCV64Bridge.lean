import Proofs.QuicInitialDeriveRISCV64Equal
import Expected.QuicInitialKeysRISCV64Child
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


variable {s' t' : RAMMachine} {done' : List UInt8} {rights : Native.Rights}


theorem completeTo (e : Entry p base s perm) {front : Front} {client server : SideLog}
    (first : Start p base s perm front t)
    (left : SideRun p base t t' perm client) (right : SideRun p base t' u perm server)
    (h : Phase p base s u 314 (reference (input (pointers base s) (count p s) (view p s).byteAt))) (result : u.regs.get? .x10 = some (dst s+96)) :
    ∃ out, RunTo p base s out perm ⟨front,client,server,restoreLog base (stack s)⟩ := by
  obtain ⟨out,path,pc,sp,regs,cursor,mem,frame⟩ := restorePath (t:=u) e ⟨h.pos,h.sp,result,h.slots⟩
  refine ⟨out,t,t',u,first,left,right,path,rfl,pc,sp,regs,cursor,frame,?_⟩
  rw [sameView p mem]
  exact h.progress

theorem RunTo.run {log} (h : RunTo p base s t perm log) : Run p base s perm log := by
  obtain ⟨a,b,c,first,left,right,path,len,pc,sp,regs,cursor,frame,post⟩ := h
  exact ⟨a,b,c,t,first,left,right,path,len,pc,sp,regs,cursor,frame,post⟩

theorem pairTo (p : Placement) (base : Address) :
    ∀ s t l r, Entry p base s l ∧ Grants p base s l →
      Entry p base t r ∧ Grants p base t r → Public p s t →
      ∃ trace, (∃ u, RunTo p base s u l trace) ∧ (∃ v, RunTo p base t v r trace) := by
  intro s t l r es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,j⟩ := et
  obtain ⟨front,a,b,left,right,ha,hb⟩ :=
    frontEqual e f g.copy j.copy pub
  obtain ⟨client,c,d,l1,r1,hc,hd⟩ := clientPair e f g j pub ha hb
  obtain ⟨server,v,w,l2,r2,hv,hw,x,y⟩ := serverPair e f g j pub hc hd
  have first := completeTo e left l1 l2 hv x
  have second := completeTo f right r1 r2 hw y
  unfold stack at first second
  rw [pub.1] at first
  exact ⟨_,first,second⟩

#print axioms pairTo
end Quic.InitialDerive.RISCV64
