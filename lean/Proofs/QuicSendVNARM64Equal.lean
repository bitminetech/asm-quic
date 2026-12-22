import Proofs.QuicActionARM64Equal
import Proofs.QuicSendVNARM64End
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


def startLog (base : Address) (s : State) := prefixLog base s.sp ++ requestLog base (stack s) (pointers s)

theorem childBound (e : Entry os base s) : (actionTrace base s).length ≤ 128 := by
  have hi : (keyAt base s).requested ≤ 120 := (actionBounds e.geometry.dBound e.geometry.sBound).2.1
  refine Nat.le_trans (Quic.Action.ARM64.traceBound os (contract e)) ?_
  split <;> omega

structure Offer (base : Address) (s t u : State) : Prop where
  given : Offered base s (startLog base s) (actionTrace base s) u
  before : Prepared base s t
  after : Returned base s u
  done : Quic.Action.Registered.Completed (keyAt base s) 1 t.mem.read8 u.mem.read8

theorem offer (e : Entry os base s) : ∃ t u, Offer base s t u := by
  obtain ⟨t,p,prep⟩ := requestPath e
  obtain ⟨u,q,r,done⟩ := invoke e prep
  exact ⟨t,u,⟨t,p,q⟩,prep,r,done⟩

theorem Offer.short (h : Offer base s t u) (e : Entry os base s) (small : ¬ (keyAt base s).fits) :
    Run os base s (startLog base s) (actionTrace base s) (.declined (declinedLog base s)) := by
  obtain ⟨v,p,out⟩ := rejected e h.before h.after h.done small
  refine ⟨u,h.given,?_,childBound e,v,p,?_,out⟩
  · simp [startLog,requestLog,prefixLog]
  · simp [declinedLog,restoreLog]

theorem Offer.long (h : Offer base s t u) (e : Entry os base s) {log : SuccessLog}
    (sent : Sent os base s u log) :
    Run os base s (startLog base s) (actionTrace base s) (.accepted log) := by
  exact ⟨u,h.given,by simp [startLog,requestLog,prefixLog],childBound e,sent⟩

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  intro s t e f pub
  have keys : keyAt base s = keyAt base t := by
    simp only [keyAt,stack,pub.1,pub.2.2.1]
  have same : startLog base s = startLog base t := by
    simp only [startLog,stack,pub.1,pub.2.1]
  have child : actionTrace base s = actionTrace base t := by rw [actionTrace,keys];rfl
  obtain ⟨a,b,left⟩ := offer e
  obtain ⟨c,d,right⟩ := offer f
  by_cases fit : (keyAt base s).fits
  · obtain ⟨x,h⟩ := approach e left.before left.after left.done fit
    obtain ⟨y,g⟩ := approach f right.before right.after right.done (keys ▸ fit)
    obtain ⟨pre,rounds,post,v,w,p,q,r,z⟩ := pairedDraw e f h.drawing g.drawing pub
    refine ⟨_,_,_,left.long e (h.sent e p r),?_⟩
    rw [same,child,sameSuccess pub]
    exact right.long f (g.sent f q z)
  · have short : declinedLog base s = declinedLog base t := by simp only [declinedLog,stack,pub.1]
    refine ⟨_,_,_,left.short e fit,?_⟩
    rw [same,child,short]
    exact right.short f (keys ▸ fit)

#print axioms equal
end Quic.SendVN.ARM64
