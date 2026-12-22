import Expected.QuicMessageHashX86Outcome
import Proofs.QuicMessageHashX86Rep
import Proofs.QuicMessageHashX86Restore

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}



def endCopyLog (base a : Val) : List Event :=
  [⟨base+119,2,[]⟩,⟨base+121,3,[]⟩,⟨base+124,11,[(.write,a+720,8)]⟩]

def suffixLog (base a sp : Val) : List Event :=
  (headerLog base a ++ setupLog base) ++
    ((List.range 32).map (byteEvent base a) ++ (endCopyLog base a ++ popLog base sp))

theorem commitPath (e : Entry link base s) (r : Resumed base s u) (h : Moving base s u t 32) :
    ∃ v, Path base t (endCopyLog base (tls s)) v ∧ Written base s v := by
  let w := {t with rip := base+121}
  have code := imageDuring (t:=t) e r h.copied (by decide)
  have mov := single121 (s:=w) code rfl h.live
  have pc : (op121 w).rip = base+124 := by
    change base+121+3 = _
    rw [BitVec.add_assoc];rfl
  have store := single124 (s:=op121 w) code pc h.live
  rw [show tls (op121 w) = tls s from h.bp] at store
  exact ⟨_,(repDone e r h).trans (mov.trans store),
    written (t:=op121 w) e r h.copied pc h.live h.bp h.sp⟩

theorem compose (e : Entry link base s) {pre body post}
    (h : Native.Run link (hashPC base) (child s) u pre body post) :
    Run link base s ⟨prefixLog base s.regs.rsp,pre,body,post,suffixLog base (tls s) s.regs.rsp⟩ := by
  have r := resumed e h
  obtain ⟨a,p,ready⟩ := setup e r
  obtain ⟨b,q,copied⟩ := repPath e r ready 32 (by decide)
  obtain ⟨c,store,done⟩ := commitPath e r copied
  obtain ⟨v,ret,mem,sp,pc,live,regs⟩ := restorePath e done
  refine ⟨child s,u,v,prefixPath e,rfl,childEntry e,childCount e,h,
    p.trans (q.trans (store.trans ret)),?_,live,pc,sp,regs,?_,?_⟩
  · change (suffixLog base (tls s) s.regs.rsp).length = 55
    simp [suffixLog,headerLog,setupLog,endCopyLog,popLog]
  · rw [mem]
    exact done.effect
  · rw [mem]
    exact done.frame

theorem equal (link : LinkProfile) (base : Val) : EqualAt link base := by
  intro s t e f pub
  obtain ⟨pre,body,post,x,y,h,g⟩ := Native.equal link (hashPC base) _ _
    (childEntry e) (childEntry f) (childPublic e f pub)
  refine ⟨_,compose e h,?_⟩
  rw [pub.1,pub.2.1]
  exact compose f g

#print axioms equal
end Quic.MessageHash.X86_64
