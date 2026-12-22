import Expected.QuicMessageHashARM64Outcome
import Proofs.QuicMessageHashARM64Restore
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


def suffixLog (base a sp : Address) :=
  headerLog base a ++ (setupLog base sp ++ (transferLog base a ++
    (exitLog base a ++ restoreLog base sp)))

theorem compose (e : Entry base delta s) {pre body post}
    (h : Native.Run (hashPC base) delta (child base s) pre body post) :
    Run base delta s ⟨prefixLog base s.sp,pre,body,post,suffixLog base (tls s) (stack s)⟩ := by
  obtain ⟨u,run⟩ := toOutput h
  have r := resumed e run
  obtain ⟨a,p,started⟩ := headerPath e r
  obtain ⟨b,q,ready⟩ := setupPath e started
  obtain ⟨c,v,copied⟩ := fourWords e ready
  obtain ⟨d,store,written⟩ := commitPath e copied
  obtain ⟨out,ret,mem,sp,pc,live,regs⟩ := restorePath e written
  refine ⟨child base s,u,out,prefixPath e,rfl,childEntry e,childCount e,run,
    p.trans (q.trans (v.trans (store.trans ret))),rfl,live,pc,sp,regs,?_,?_⟩
  · rw [mem]
    exact written.effect
  · rw [mem]
    exact written.stable.away e

theorem equal (base delta : Address) : EqualAt base delta := by
  intro s t e f pub
  obtain ⟨pre,body,post,h,g⟩ := Native.equal (hashPC base) delta _ _
    (childEntry e) (childEntry f) (childVisible e f pub)
  refine ⟨_,compose e h,?_⟩
  rw [pub.1,pub.2.1,show stack s = stack t from congrArg (· - 112) pub.1]
  exact compose f g

#print axioms equal
end Quic.MessageHash.ARM64
