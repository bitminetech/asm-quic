import Proofs.QuicDeriveSecretX86Exit
namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {log : Quic.ExpandLabel.X86_64.Trace}

def trace (base sp : Val) (pre : List Observation)
    (body : List Crypto.X86_64.Event) (post : List Observation)
    (expand : Quic.ExpandLabel.X86_64.Trace) : Trace :=
  ⟨prefixLog base sp,pre,body,post,setupLog base sp,expand,popLog base sp⟩

theorem compose (e : Entry link base s) (g : Grants os base s) {pre body post}
    (first : Native.Run link (hashPC base) (child s) t pre body post)
    (mid : Path base t (setupLog base s.regs.rsp) u) (r : Ready base s t u)
    (done : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) u v log) :
    Run os link base s (trace base s.regs.rsp pre body post log) := by
  have h := resumed e first
  obtain ⟨w,ptr,effect⟩ := r.endCall e h done
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e w
  refine ⟨child s,t,u,v,out,prefixPath e,rfl,childEntry e,childCount e,first,mid,rfl,
    r.entry e g h,done,last,rfl,live,pc,sp,ret.trans ptr,regs,?_⟩
  rw [mem]
  exact effect

theorem equal (os : OS) (link : LinkProfile) (base : Val) : EqualAt os link base := by
  rintro s t ⟨e,g⟩ ⟨f,k⟩ pub
  obtain ⟨pre,body,post,a,b,left,right⟩ := Native.equal link (hashPC base) _ _
    (childEntry e) (childEntry f) (childPublic e f pub)
  have head := resumed e left
  have other := resumed f right
  obtain ⟨x,m,r⟩ := setup e g head
  obtain ⟨y,n,z⟩ := setup f k other
  obtain ⟨log,v,w,i,j⟩ := pair os (expandPC base) x y
    (r.entry e g head) (z.entry f k other) (r.visible z pub)
  refine ⟨_,compose e g left m r i,?_⟩
  rw [pub.1]
  exact compose f k right n z j

#print axioms equal
end Quic.DeriveSecret.X86_64
