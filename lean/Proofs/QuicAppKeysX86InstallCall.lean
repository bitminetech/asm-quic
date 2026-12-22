import Proofs.QuicAppKeysX86Children
namespace Quic.AppKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.AppKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu}

theorem poolPC (base : Val) :
    Quic.InstallKeys.X86_64.childPC (installPC base) = Quic.NextRxKeys.X86_64.childPC (nextPC base) := by
  simp only [installPC,nextPC,Quic.InstallKeys.X86_64.childPC,Quic.NextRxKeys.X86_64.childPC,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

structure ReadyInstall (base : Val) (s t : Cpu) : Prop extends Prepared base s t 100 where
  pc : t.rip = installPC base
  args : Quic.InstallKeys.X86_64.pointers (installPC base) t = pair (pointers base s)

theorem ReadyInstall.entry (r : ReadyInstall base s t) (e : Entry base s) (g : Grants os link base s) :
    Quic.InstallKeys.X86_64.Entry (installPC base) t ∧ Quic.InstallKeys.X86_64.Grants os (installPC base) t := by
  obtain ⟨b,grant⟩ := g.install t r.available r.args
  obtain ⟨lo,hi,al,valid⟩ := r.stackBounds e (n:=1624) (by decide)
  have labels := r.frame.constants e.inputs e.labels
  refine ⟨⟨r.pc,r.live,r.df,b.codeEnd,b.code,b.codeSeparate,b.codeValid,r.valid e,lo,hi,al,valid,
    ?_,?_,r.allowed e,b.roleValid,b.flagsValid,b.expandValid⟩,grant⟩
  · rw [Quic.InstallKeys.X86_64.bottom,r.sp,r.args]
    exact e.inputs.installation (smaller e (n:=1624) (by decide))
  · rw [poolPC];exact labels.pool

theorem ReadyInstall.visible (r : ReadyInstall base s t) (q : ReadyInstall base x y)
    (e : Entry base s) (f : Entry base x) (pub : Public s x) :
    Quic.InstallKeys.X86_64.Public t y := by
  have ⟨_,c,_,_,_,role⟩ := pub
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have eq := r.args.trans ((congrArg pair (samePointers pub base)).trans q.args.symm)
  exact ⟨sp,congrArg Quic.InstallKeys.Args.index eq,congrArg Quic.InstallKeys.Args.client eq,
    congrArg Quic.InstallKeys.Args.server eq,r.owner.trans (c.trans q.owner.symm),ret,
    (r.roleEq e).trans (role.trans (q.roleEq f).symm)⟩

def AfterInstall (base : Val) (s t u : Cpu) :=
  Resumed base s u 100 ∧
    Quic.InstallKeys.Post (low s 1624) 1632 (pair (pointers base s)) t.mem.read u.mem.read

theorem ReadyInstall.finish (r : ReadyInstall base s t) (e : Entry base s) {log}
    (run : Quic.InstallKeys.X86_64.RunTo os (installPC base) t u log)
    (df : u.flags.df = false) : AfterInstall base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  rw [Quic.InstallKeys.X86_64.bottom,r.sp,r.args] at post
  refine ⟨r.resume e live pc sp regs df ?_,post⟩
  exact fun a f w => post.frame a (highAway e (n:=1624) (by decide) f) (fun h => w (.inl (.inr h)))

theorem installPair (e : Entry base s) (f : Entry base x)
    (g : Grants os link base s) (j : Grants os link base x) (pub : Public s x)
    (r : ReadyInstall base s t) (q : ReadyInstall base x y) :
    ∃ log u v, Install os base t u log ∧ Install os base y v log ∧
      AfterInstall base s t u ∧ AfterInstall base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.InstallKeys.X86_64.equalSustained os
    (installPC base) t y l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi,q.finish f z zi⟩

end Quic.AppKeys.X86_64
