import Proofs.QuicAppKeysARM64Children
namespace Quic.AppKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



variable {x y : State}

theorem scratch (e : Entry base s) :
    Covers (stack s-1680) 1680 (pointers base s).tmp 32 := by
  have room : 1680 ≤ (stack s).toNat := by rw [stackNat e];have := e.room;omega
  have up := Quic.ExpandLabel.ARM64.minusNat (stack s) 176 (by omega)
  have down := Quic.ExpandLabel.ARM64.minusNat (stack s) 1680 room
  change (stack s-176).toNat = _ at up
  change (stack s-1680).toNat = _ at down
  change Covers _ _ (stack s-176) _
  unfold Covers within
  intros
  omega

structure ReadyNext (base : Address) (s t : State) : Prop extends Resident base s t where
  pc : t.pc = nextPC base
  link : reg t 30 = base+88
  args : Quic.NextRxKeys.ARM64.pointers (nextPC base) t = updateArgs (pointers base s)

theorem ReadyNext.entry (r : ReadyNext base s t) (e : Entry base s) (g : Grants os base delta s) :
    Quic.NextRxKeys.ARM64.Entry (nextPC base) t ∧ Quic.NextRxKeys.ARM64.Grants os (nextPC base) t := by
  obtain ⟨b,grant⟩ := g.next t r.available r.args
  have labels := (r.frame e).constants e.inputs e.labels
  refine ⟨⟨r.pc,r.live,r.align e,?_,b.codeEnd,b.code,b.codeFree,b.readStack,b.writeStack,?_,
    labels.pool,b.roleRead,r.allowed e,labels.ku,b.hpRead,b.hpWrite⟩,grant⟩
  · rw [r.sp,stackNat e];have := e.room;omega
  · rw [Quic.NextRxKeys.ARM64.bottom,r.sp,r.args]
    exact e.inputs.next (smaller e (n:=1680) (by decide)) (scratch e)

theorem ReadyNext.visible (r : ReadyNext base s t) (q : ReadyNext base x y)
    (e : Entry base s) (f : Entry base x) (pub : Public s x) :
    Quic.NextRxKeys.ARM64.Public t y := by
  have ⟨sp,c,_,_,_,role⟩ := pub
  refine ⟨?_,r.owner.trans (c.trans q.owner.symm),r.link.trans q.link.symm,
    (r.roleEq e).trans (role.trans (q.roleEq f).symm)⟩
  rw [r.sp,q.sp,stack,stack,sp]

def AfterNext (base : Address) (s t u : State) :=
  Resident base s u ∧ u.pc = base+88 ∧ reg u 0 = reg s 19+1944 ∧
    Quic.NextRxKeys.Post (stack s-1680) 1680 (updateArgs (pointers base s)) t.mem.read8 u.mem.read8

theorem ReadyNext.finish (r : ReadyNext base s t) (e : Entry base s) {log}
    (run : Quic.NextRxKeys.ARM64.RunTo os (nextPC base) t u log)
    (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.NextRxKeys.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    AfterNext base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  rw [Quic.NextRxKeys.ARM64.bottom,r.sp,r.args] at post
  refine ⟨r.advance e sp live regs keep ?_,pc.trans r.link,ret.trans (congrArg (· + 1944) r.owner),post⟩
  intro a far w
  apply cells
  refine ⟨?_,?_⟩
  · unfold Quic.NextRxKeys.ARM64.free
    rw [r.sp,stackNat e]
    unfold above at far
    omega
  · intro busy
    apply w
    right
    change within (reg t 19+1896) 48 a at busy
    rw [r.owner] at busy
    exact busy

theorem nextPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base delta s) (j : Grants os base delta x) (pub : Public s x)
    (r : ReadyNext base s t) (q : ReadyNext base x y) :
    ∃ log u v, Next os base t u log ∧ Next os base y v log ∧
      AfterNext base s t u ∧ AfterNext base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi,wc⟩,⟨v,z,zi,zc⟩⟩ := Quic.NextRxKeys.ARM64.equalSustained os
    (nextPC base) t y l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi wc,q.finish f z zi zc⟩

end Quic.AppKeys.ARM64
