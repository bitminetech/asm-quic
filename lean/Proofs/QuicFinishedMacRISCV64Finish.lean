import Proofs.QuicFinishedMacRISCV64Return
import Expected.QuicFinishedMacRISCV64Outcome

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def front (base : Address) (s : RAMMachine) := initLog base s ++ setupLog base
def transferLog (base : Address) (s : RAMMachine) := countLog base s ++ dispatchLog base

theorem start (e : Entry p base s perm) :
    ∃ t, Path base s (front base s) t ∧ Ready p base s t := by
  obtain ⟨a,b,pos,r,h⟩ := initHeaders e
  obtain ⟨t,c,v⟩ := setup e pos r h
  exact ⟨t,b.trans c,v⟩

theorem tailRun (e : Entry p base s perm) (g : Grants p base s perm) (h : Digested p base s t) :
    ∃ x y z, Path base t (transferLog base s) x ∧
      Quic.Copy.RISCV64.ObservedReplay x (copyLog base s) y ∧
      Path base y (launchLog base s) z ∧ Launched p base s z := by
  obtain ⟨a,b,f⟩ := setCount h e
  obtain ⟨x,c,r⟩ := dispatch f e
  obtain ⟨y,d,i⟩ := copyCall e g r
  obtain ⟨z,l,m⟩ := launch i e
  exact ⟨x,y,z,b.trans c,d,l,m⟩

def trace (base : Address) (s : RAMMachine) (expand : Quic.ExpandLabel.RISCV64.Trace)
    (before : List Observation) (sha : List Crypto.RISCV64.Access) (after : List Observation)
    (mac : List (List Crypto.RISCV64.Access)) : Trace :=
  ⟨front base s,expand,hashLog base,before,sha,after,transferLog base s,copyLog base s,
    launchLog base s,mac,restoreLog base (stack s)⟩

theorem compose (e : Entry p base s perm) (r : Grants p base s perm) {a b c d f g : RAMMachine}
    {expand pre sha after}
    (initial : Path base s (front base s) a) (run : Expansion p base a b perm expand)
    (setup : Path base b (hashLog base) c) (hc : Entered p base s c)
    (hash : Quic.MessageHash.RISCV64.RunTo p (hashPC base) c d pre sha after)
    (transfer : Path base d (transferLog base s) f)
    (copy : Quic.Copy.RISCV64.ObservedReplay f (copyLog base s) g)
    (pack : Path base g (launchLog base s) t) (h : Launched p base s t) :
    ∃ mac, Run p base s perm (trace base s expand pre sha after mac) ∧
      Direct.Inner (hmacPC base) (cpu p base t perm) (salt p s t) (ikm p s t) mac := by
  have lease := e.lease _ h.frame
  obtain ⟨d',mac,u,body,matchOut,_,grants,exec,inner,bound,eff⟩ :=
    Direct.child lease.environment lease.fetch (matched h) (loaded e h) (ready e h)
  obtain ⟨done,result⟩ := writtenBack e h matchOut exec inner eff
  obtain ⟨out,last,pc,sp,saved,status,mem,frame⟩ := restorePath e done
  refine ⟨mac,⟨a,b,c,d,f,g,t,u,out,initial,rfl,run.1,run.2,setup,rfl,
    hc.entry r,hc.countEq e,hash,transfer,rfl,copy,copyLength _ _,pack,rfl,body,bound,grants,last,rfl,
    pc,sp,saved,status,frame,?_⟩,inner⟩
  have same : (view p out).byteAt = (view p u).byteAt := by
    funext a
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact congrArg (fun m => m[(p.physical a).toNat]?) mem
  rw [same]
  exact result

end Quic.FinishedMac.RISCV64
