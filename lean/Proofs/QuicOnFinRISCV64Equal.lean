import Proofs.QuicOnFinRISCV64Clear
import Proofs.QuicFinishedMacRISCV64Equal
import Expected.QuicOnFinRISCV64Outcome

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


def middle (base : Address) (s : RAMMachine) :=
  repairLog base s ++ setupLog base ++ copyLog base s 32 ++ callLog base s

def trace (base : Address) (s : RAMMachine) (mac : Quic.FinishedMac.RISCV64.Trace) : Trace :=
  .verify (front base s) mac (middle base s) (Quic.Equal.RISCV64.traceAt (compareKey base s)) (finalLog base s)

theorem complete (e : Entry p base s perm) (g : Grants p base s perm)
    (ok : Quic.OnFin.length (pointers base s) = 32)
    (path : Path base s (front base s) t) (r : Ready p base s t) {mac}
    (run : Quic.FinishedMac.RISCV64.Run p (macPC base) t perm mac) :
    Run p base s perm (trace base s mac) := by
  obtain ⟨a,b,c,d,f,h,j,k,u,detail⟩ := run
  have childRun : Quic.FinishedMac.RISCV64.RunTo p (macPC base) t u perm mac :=
    ⟨a,b,c,d,f,h,j,k,detail⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,exit⟩ := detail
  obtain ⟨v,p66,pos,held,arg⟩ := recover e (resume e r exit)
  obtain ⟨q,p82,initial⟩ := setup e pos held arg
  obtain ⟨w,p94,done⟩ := copyWire e initial ok (Nat.le_refl 32)
  obtain ⟨x,foot,p112,frame,staged,entry⟩ := compareCall e g done
  obtain ⟨y,steps,len,value⟩ := result e ok frame staged entry
  obtain ⟨out,last,post⟩ := conclude e value
  refine ⟨ok,t,u,x,y,out,foot,path,rfl,(r.entry e g).1,childRun,
    ((p66.trans p82).trans p94).trans p112,?_,entry,steps,len,last,rfl,post⟩
  rw [middle,List.length_append,List.length_append,copyLength]
  rfl

theorem sameCopy (base : Address) (h : Public p s t) (n : Nat) :
    copyLog base s n = copyLog base t n := by
  induction n with
  | zero => rfl
  | succ i ih => simp only [copyLog,ih,stepLog,slot,stack,h.1,h.2.2.1]

theorem equal (base : Address) : EqualAt base := by
  rintro p s t l r ⟨e,g⟩ ⟨f,j⟩ pub
  have lengthEq : Quic.OnFin.length (pointers base s) = Quic.OnFin.length (pointers base t) := by
    simp only [Quic.OnFin.length,pointers,pub.2.2.1,pub.2.2.2.1]
  by_cases ok : Quic.OnFin.length (pointers base s) = 32
  · have ok' := lengthEq.symm.trans ok
    obtain ⟨a,pa,ha⟩ := launch e ok
    obtain ⟨b,pb,hb⟩ := launch f ok'
    obtain ⟨mac,left,right⟩ := Quic.FinishedMac.RISCV64.equal (macPC base)
      p a b l r (ha.entry e g) (hb.entry f j) (ha.visible hb e f pub)
    refine ⟨trace base s mac,complete e g ok pa ha left,?_⟩
    have same : trace base s mac = trace base t mac := by
      simp only [trace,front,testLog,middle,repairLog,part,callLog,compareKey,finalLog,clearLog,
        slot,stack,pub.1,pub.2.2.2.2.1,sameCopy base pub]
    rw [same]
    exact complete f j ok' pb hb right
  · have bad : Quic.OnFin.length (pointers base t) ≠ 32 := by rwa [← lengthEq]
    refine ⟨.reject (rejectLog base s),⟨ok,rfl,reject e ok⟩,?_⟩
    have same : rejectLog base s = rejectLog base t := by simp only [rejectLog,testLog,stack,pub.1]
    rw [same]
    exact ⟨bad,rfl,reject f bad⟩

#print axioms equal

end Quic.OnFin.RISCV64
