import Proofs.QuicFinMessageRISCV64Child
import Proofs.QuicFinishedMacRISCV64Equal
import Expected.QuicFinMessageRISCV64Outcome
noncomputable section
namespace Quic.FinMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


def trace (base : Address) (s : RAMMachine) (mac : Quic.FinishedMac.RISCV64.Trace) : Trace :=
  ⟨front base s,mac,quiet base 62 :: restoreLog base (stack s)⟩

theorem complete (e : Entry p base s perm) (g : Grants p base s perm)
    (path : Path base s (front base s) t) (r : Ready p base s t) {mac}
    (run : Quic.FinishedMac.RISCV64.Run p (macPC base) t perm mac) :
    Run p base s perm (trace base s mac) := by
  obtain ⟨a,b,c,d,f,h,j,k,u,detail⟩ := run
  have childRun : Quic.FinishedMac.RISCV64.RunTo p (macPC base) t u perm mac :=
    ⟨a,b,c,d,f,h,j,k,detail⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,exit⟩ := detail
  obtain ⟨pc,sp,regs,_,frame,out⟩ := exit
  rw [r.low,r.args,r.length e] at out
  have post := finish e.buffers e.length (by decide) r.data out
  have slots : Slots p s u := by
    intro i hi
    refine Eq.trans ?_ (r.held.slots i hi)
    apply mapped_agrees
    intro j hj
    have loc := spillInside e hi hj
    have notDst : ¬within (dst s) 36 (offset (slot s i) j) := fun hit =>
      e.buffers.dst.apart _ hit loc
    apply out.frame
    · change ¬within (bottom s) 1920 (offset (slot s i) j)
      rw [slot,offsetPlus,within,offset,offset_nat _ _ (by
        have := (floor e).fits;omega),stackNat e,bottomNat e]
      have := e.lower;omega
    · exact fun hit => e.buffers.tls.apart _ (e.buffers.digest hit) loc
    · exact fun hit => notDst (e.buffers.member hit)
  have pos : At p base s u 62 :=
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken frame r.subset)⟩
  have dstPtr : HasWord u 19 (dst s) := (regs 4 (by decide)).trans r.held.arg
  have stackPtr : HasWord u 2 (stack s) := sp.trans r.held.sp
  obtain ⟨p62,a66⟩ := pos.addi e dstPtr (.inr (valid 19 (by decide))) 10 (valid 10 (by decide)) 36 site62
  have back : Written p base s (set u (offset base 66) 10 (dst s+36)) :=
    ⟨a66,carried a66 stackPtr (by decide),written a66 (by decide),slots⟩
  obtain ⟨v,last,pc',sp',saved,cursor,mem,frame'⟩ := restorePath e back
  refine ⟨t,u,v,path,rfl,(r.entry e g).1,childRun,p62.trans last,rfl,pc',sp',saved,cursor,frame',?_⟩
  have same : (view p v).byteAt = (view p u).byteAt := by
    funext a
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact congrArg (fun m => m[(p.physical a).toNat]?) mem
  rw [same]
  exact post

theorem equal (base : Address) : EqualAt base := by
  rintro p s t l r ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,pa,ha⟩ := launch e
  obtain ⟨b,pb,hb⟩ := launch f
  obtain ⟨mac,left,right⟩ := Quic.FinishedMac.RISCV64.equal (macPC base)
    p a b l r (ha.entry e g) (hb.entry f j) (ha.visible hb e f pub)
  refine ⟨trace base s mac,complete e g pa ha left,?_⟩
  have same : trace base s mac = trace base t mac := by simp only [trace,front,stack,pub.1,pub.2.2.1]
  rw [same]
  exact complete f j pb hb right

#print axioms equal


end Quic.FinMessage.RISCV64
