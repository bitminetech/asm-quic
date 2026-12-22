import Proofs.QuicKeyUpdateX86Children
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


structure ReadyTx (base : Val) (s t : Cpu) : Prop extends Prepared base s t 368 where
  pc : t.rip = childPC base
  params : Quic.DeriveKeys.X86_64.pointers (childPC base) t = derive (pointers base s) s.mem.read

theorem ReadyTx.entry (r : ReadyTx base s t) (e : Entry base s) (g : Grants os base s) :
    Quic.DeriveKeys.X86_64.Entry (childPC base) t ∧ Quic.DeriveKeys.X86_64.Grants os (childPC base) t := by
  obtain ⟨image,rights⟩ := g.derive t (r.available e) r.params
  obtain ⟨lo,hi,al,valid⟩ := r.stackBounds e (n:=1528) (by decide)
  refine ⟨⟨r.pc,r.live,r.df,g.childEnd,image,?_,fun i hi => (g.childFree i hi).2.2,r.valid e,
    lo,hi,al,valid,?_,?_,?_⟩,rights⟩
  · intro i hi
    have sep := g.childFree i hi
    refine ⟨?_,?_⟩
    · unfold Quic.DeriveKeys.X86_64.stackFree
      rw [r.room e]
      have x := sep.1
      have := e.stackLower
      unfold stackFree outside at x
      unfold outside
      omega
    · have dst : t.regs.rsi = field (pointers base s) 1656 := congrArg Quic.DeriveKeys.Args.dst r.params
      rw [dst]
      exact fun w => sep.2.1 (e.inputs.allow (by decide) (by decide) w)
  · rw [Quic.DeriveKeys.X86_64.bottom,r.sp,r.params]
    exact e.inputs.forDerive (smaller e (n:=1528) (by decide)) _
  · rw [r.params]
    exact (r.frame.constants e.inputs e.labels).labels
  · rw [Quic.DeriveKeys.X86_64.expandPC,childPC,BitVec.sub_sub]
    exact e.expandValid

theorem ReadyTx.visible (r : ReadyTx base s t) (q : ReadyTx base x y)
    (pub : Public s x) : Quic.DeriveKeys.X86_64.Public t y := by
  have rg : role (pointers base s) s.mem.read = role (pointers base x) x.mem.read := by
    have h := pub.2.2.2
    rw [Quic.NextRxKeys.X86_64.wordRead,Quic.NextRxKeys.X86_64.wordRead] at h
    exact h
  have eq : derive (pointers base s) s.mem.read = derive (pointers base x) x.mem.read := by
    unfold derive ownSlot
    rw [rg,samePointers pub]
  have same := r.params.trans (eq.trans q.params.symm)
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  exact ⟨sp,congrArg Quic.DeriveKeys.Args.secret same,congrArg Quic.DeriveKeys.Args.dst same,ret⟩

def AfterTx (base : Val) (s t u : Cpu) :=
  Resumed base s u 368 ∧ u.regs.r12 = t.regs.r12 ∧
    Quic.DeriveKeys.Post (low s 1528) 1536 (derive (pointers base s) s.mem.read) t.mem.read u.mem.read

theorem ReadyTx.finish (r : ReadyTx base s t) (e : Entry base s) {log}
    (run : Quic.DeriveKeys.X86_64.RunTo os (childPC base) t u log)
    (df : u.flags.df = false) : AfterTx base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,_,regs,post⟩ := run
  rw [Quic.DeriveKeys.X86_64.bottom,r.sp,r.params] at post
  refine ⟨r.resume e live pc sp regs df ?_,congrArg (fun z => z.2.2.1) regs,post⟩
  intro a f w
  apply post.frame a (highAway e (n:=1528) (by decide) f)
  rw [Quic.DeriveKeys.length]
  exact fun h => w (e.inputs.allow (i:=1656) (k:=48) (by decide) (by decide) h)

theorem txPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : ReadyTx base s t) (q : ReadyTx base x y) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧
      AfterTx base s t u ∧ AfterTx base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.DeriveKeys.X86_64.equalSustained os
    (childPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi,q.finish f z zi⟩

end Quic.KeyUpdate.X86_64
