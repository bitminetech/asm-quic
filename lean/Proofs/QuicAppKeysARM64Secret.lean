import Expected.QuicAppKeysARM64Invoke
import Proofs.QuicDeriveSecretARM64Equal
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u : State} {os : OS}

open Quic.MessageHash.ARM64 (toOutput)
variable {v : State} {log : Quic.ExpandLabel.ARM64.Trace}

def Sustained (os : OS) (base delta : Address) (s : State) (log : Trace) :=
  ∃ out, RunTo os base delta s out log ∧ Retained s.mem out.mem ∧
    ∀ a, clear s a → out.mem.cells a = s.mem.cells a

theorem sustain (e : Entry base delta s) (g : Grants os base s) {pre body post}
    (first : Quic.MessageHash.ARM64.RunTo (hashPC base) delta (child base s) t pre body post)
    (mid : Path base t (setupLog base) u) (r : Ready base s t u)
    (done : Quic.ExpandLabel.ARM64.Returned os (expandPC base) u log v) :
    Sustained os base delta s (trace base s.sp pre body post log) := by
  have h := resumed e first
  obtain ⟨w,ptr,effect⟩ := r.endCall e h g done
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e w
  have cells (a : Address) (ha : clear s a) : out.mem.cells a = s.mem.cells a := by
    have old := done.2.clearRead (r.entry e g h) (r.clear e a ha.1 ha.2.2)
    rw [r.mem] at old
    rw [mem]
    exact old.trans (h.cell e _ ha.1 ha.2.1)
  refine ⟨out,?_,by rw [mem];exact w.keep,cells⟩
  refine ⟨child base s,t,u,v,prefixPath e,rfl,childEntry e,childCount e,first,mid,rfl,
    r.entry e g h,done.1,last,rfl,live,pc,sp,ret.trans ptr,regs,?_⟩
  rw [mem]
  exact effect

theorem equalSustained (os : OS) (base delta : Address) : ∀ s t,
    Entry base delta s ∧ Grants os base s → Entry base delta t ∧ Grants os base t →
    Public s t → ∃ log, Sustained os base delta s log ∧ Sustained os base delta t log := by
  rintro s t ⟨e,g⟩ ⟨f,k⟩ pub
  obtain ⟨pre,body,post,p,q⟩ := Native.equal (hashPC base) delta _ _
    (childEntry e) (childEntry f) (childVisible e f pub)
  obtain ⟨a,left⟩ := toOutput p
  obtain ⟨b,right⟩ := toOutput q
  have head := resumed e left
  have other := resumed f right
  obtain ⟨x,m,r⟩ := setup e head
  obtain ⟨y,n,z⟩ := setup f other
  obtain ⟨log,v,w,i,j⟩ := Quic.ExpandLabel.ARM64.pairTo os (expandPC base) x y
    (r.entry e g head) (z.entry f k other) (r.visible z pub)
  refine ⟨_,sustain e g left m r i,?_⟩
  rw [pub.1]
  exact sustain f k right n z j

#print axioms equalSustained
end Quic.DeriveSecret.ARM64
