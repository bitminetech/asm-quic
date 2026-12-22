import Proofs.QuicSendVNRISCV64End
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


def startLog (base : Address) (s : RAMMachine) := pre base s ++ requestLog base s

theorem childBound (e : Entry p base s perm) : (actionTrace p base s).length ≤ 128 := by
  have hi : (keyAt p base s).requested ≤ 120 := (actionBounds e.geometry.dBound e.geometry.sBound).2.1
  unfold actionTrace Quic.Action.RISCV64.traceAt
  split <;> simp only [Quic.Action.RISCV64.headTrace,Quic.Action.RISCV64.tailTrace,
    Quic.Action.RISCV64.beginTrace,Quic.Action.RISCV64.shortTrace,Quic.Action.RISCV64.loopLength,
    Quic.Action.RISCV64.payloadWords,List.length_append,List.length_cons,List.length_nil] <;> omega

structure Offer (p : Placement) (base : Address) (s t u : RAMMachine) : Prop where
  given : Offered p base s (startLog base s) (actionTrace p base s) u
  before : Prepared p base s t
  after : Returned p base s u
  done : Quic.Action.Registered.Completed (keyAt p base s) 1 (view p t).byteAt (view p u).byteAt

theorem offer (e : Entry p base s perm) : ∃ t u, Offer p base s t u := by
  obtain ⟨v,a,h⟩ := sizes e
  obtain ⟨t,b,prep⟩ := request e h
  obtain ⟨u,q,r,done⟩ := invoke e prep
  exact ⟨t,u,⟨t,a.trans b,q⟩,prep,r,done⟩

theorem Offer.short (h : Offer p base s t u) (e : Entry p base s perm) (small : ¬ (keyAt p base s).fits) :
    Run p base s (startLog base s) (actionTrace p base s) (.declined (declinedLog base s)) := by
  obtain ⟨v,path,out⟩ := rejected e h.before h.after h.done small
  refine ⟨u,h.given,?_,childBound e,v,path,?_,out⟩
  · simp [startLog,requestLog,pre]
  · simp [declinedLog,restoreLog]

theorem Offer.long (h : Offer p base s t u) (e : Entry p base s perm) {log : SuccessLog}
    (sent : Sent p base s u log) :
    Run p base s (startLog base s) (actionTrace p base s) (.accepted log) := by
  exact ⟨u,h.given,by simp [startLog,requestLog,pre],childBound e,sent⟩

theorem equal (base : Address) : EqualAt base := by
  intro p s t r q e f pub
  have keys : keyAt p base s = keyAt p base t := by
    simp only [keyAt,stack,pub.1,pub.2.2.1]
  have same : startLog base s = startLog base t := by
    simp only [startLog,pre,requestLog,stack,pub.1,pub.2.1]
  have child : actionTrace p base s = actionTrace p base t := by rw [actionTrace,keys];rfl
  obtain ⟨a,b,left⟩ := offer e
  obtain ⟨c,d,right⟩ := offer f
  by_cases fit : (keyAt p base s).fits
  · obtain ⟨x,h⟩ := approach e left.before left.after left.done fit
    obtain ⟨y,g⟩ := approach f right.before right.after right.done (keys ▸ fit)
    obtain ⟨l,rounds,last,one,two⟩ := Quic.Random.RISCV64.equal (randomPC base) p x y r q
      (randomEntry e h.drawing) (randomEntry f g.drawing) (randomPublic h.drawing g.drawing pub)
    refine ⟨_,_,_,left.long e (h.sent e one),?_⟩
    rw [same,child,sameSuccess pub]
    exact right.long f (g.sent f two)
  · have short : declinedLog base s = declinedLog base t := by simp only [declinedLog,stack,pub.1]
    refine ⟨_,_,_,left.short e fit,?_⟩
    rw [same,child,short]
    exact right.short f (keys ▸ fit)

#print axioms equal
end Quic.SendVN.RISCV64
