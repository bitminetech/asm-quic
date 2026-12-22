import Proofs.QuicDeriveSecretRISCV64Restore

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

open Quic.MessageHash.RISCV64 (RunTo)

def trace (base sp : Address) (pre : List Observation) (body : List Crypto.RISCV64.Access)
    (post : List Observation) (expand : Quic.ExpandLabel.RISCV64.Trace) : Trace :=
  ⟨prefixLog base sp,pre,body,post,setupLog base,expand,restoreLog base sp⟩

theorem compose (e : Entry p base s perm) (g : Grants p base s perm)
    (path : Path base s (prefixLog base (stack s)) t) (h : Entered p base s t)
    {pre body post} {v w : RAMMachine} {log}
    (first : RunTo p (hashPC base) t u pre body post)
    (mid : Path base u (setupLog base) v) (r : Ready p base s u v)
    (done : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) v w perm log) :
    Run p base s perm (trace base (stack s) pre body post log) := by
  have z := r.endCall e (resumed e h first) done
  obtain ⟨out,last,final⟩ := restorePath e z
  exact ⟨t,u,v,w,out,path,rfl,h.hashEntry e,h.countEq e,first,mid,rfl,r.entry e g,done,last,rfl,final⟩

theorem equal (base : Address) : EqualAt base := by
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
  obtain ⟨log,v1,v2,o1,o2⟩ := pair p (expandPC base) l k ra rb (r.entry e c) (z.entry f d) (r.visible z pub)
  refine ⟨_,compose e c q h left m r o1,?_⟩
  rw [sp]
  exact compose f d w g right n z o2

#print axioms equal
end Quic.DeriveSecret.RISCV64
