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

theorem poolPC (base : Address) :
    Quic.InstallKeys.ARM64.childPC (installPC base) = Quic.NextRxKeys.ARM64.childPC (nextPC base) := by
  simp only [installPC,nextPC,Quic.InstallKeys.ARM64.childPC,Quic.NextRxKeys.ARM64.childPC,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

structure ReadyInstall (base : Address) (s t : State) : Prop extends Resident base s t where
  pc : t.pc = installPC base
  link : reg t 30 = base+84
  args : Quic.InstallKeys.ARM64.pointers (installPC base) t = pair (pointers base s)

theorem ReadyInstall.entry (r : ReadyInstall base s t) (e : Entry base s) (g : Grants os base delta s) :
    Quic.InstallKeys.ARM64.Entry (installPC base) t ∧ Quic.InstallKeys.ARM64.Grants os (installPC base) t := by
  obtain ⟨b,grant⟩ := g.install t r.available r.args
  have labels := (r.frame e).constants e.inputs e.labels
  refine ⟨⟨r.pc,r.live,r.align e,?_,b.codeEnd,b.code,b.codeFree,b.readStack,b.writeStack,?_,
    ?_,b.roleRead,r.allowed e,b.flagsRead,b.flagsWrite⟩,grant⟩
  · rw [r.sp,stackNat e];have := e.room;omega
  · rw [Quic.InstallKeys.ARM64.bottom,r.sp,r.args]
    exact e.inputs.installation (smaller e (n:=1600) (by decide))
  · rw [poolPC];exact labels.pool

theorem ReadyInstall.visible (r : ReadyInstall base s t) (q : ReadyInstall base x y)
    (e : Entry base s) (f : Entry base x) (pub : Public s x) :
    Quic.InstallKeys.ARM64.Public t y := by
  have ⟨sp,c,_,_,_,role⟩ := pub
  have eq := r.args.trans ((congrArg pair (samePointers pub base)).trans q.args.symm)
  refine ⟨?_,r.owner.trans (c.trans q.owner.symm),
    congrArg Quic.InstallKeys.Args.index eq,congrArg Quic.InstallKeys.Args.client eq,
    congrArg Quic.InstallKeys.Args.server eq,r.link.trans q.link.symm,
    (r.roleEq e).trans (role.trans (q.roleEq f).symm)⟩
  rw [r.sp,q.sp,stack,stack,sp]

def AfterInstall (base : Address) (s t u : State) :=
  Resident base s u ∧ u.pc = base+84 ∧
    Quic.InstallKeys.Post (stack s-1600) 1600 (pair (pointers base s)) t.mem.read8 u.mem.read8

theorem ReadyInstall.finish (r : ReadyInstall base s t) (e : Entry base s) {log}
    (run : Quic.InstallKeys.ARM64.RunTo os (installPC base) t u log)
    (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.InstallKeys.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    AfterInstall base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  rw [Quic.InstallKeys.ARM64.bottom,r.sp,r.args] at post
  refine ⟨r.advance e sp live regs keep ?_,pc.trans r.link,post⟩
  intro a far w
  apply cells
  refine ⟨?_,?_⟩
  · unfold Quic.InstallKeys.ARM64.free
    rw [r.sp,stackNat e]
    unfold above at far
    omega
  · intro busy
    apply w
    left;right
    rw [← r.args]
    have eq : Quic.InstallKeys.writable (Quic.InstallKeys.ARM64.pointers 0 t) a =
        Quic.InstallKeys.writable (Quic.InstallKeys.ARM64.pointers (installPC base) t) a := by
      simp only [Quic.InstallKeys.writable,Quic.InstallKeys.output,Quic.InstallKeys.record,
        Quic.InstallKeys.space,Quic.InstallKeys.ARM64.pointers] <;> rfl
    exact eq.mp busy

theorem installPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base delta s) (j : Grants os base delta x) (pub : Public s x)
    (r : ReadyInstall base s t) (q : ReadyInstall base x y) :
    ∃ log u v, Install os base t u log ∧ Install os base y v log ∧
      AfterInstall base s t u ∧ AfterInstall base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi,wc⟩,⟨v,z,zi,zc⟩⟩ := Quic.InstallKeys.ARM64.equalSustained os
    (installPC base) t y l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi wc,q.finish f z zi zc⟩

end Quic.AppKeys.ARM64
