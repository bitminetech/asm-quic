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

variable {x y : Cpu}

theorem scratch (e : Entry base s) : Covers (low s 1704) 1712 (pointers base s).nextTmp 32 := by
  have := e.stackLower
  change Covers _ _ (low s 136) _
  unfold Covers within
  rw [lower e (by decide),lower e (by decide)]
  intros
  omega

structure ReadyNext (base : Val) (s t : Cpu) : Prop extends Prepared base s t 399 where
  pc : t.rip = nextPC base
  args : Quic.NextRxKeys.X86_64.pointers (nextPC base) t = nextArgs (pointers base s)

theorem ReadyNext.entry (r : ReadyNext base s t) (e : Entry base s) (g : Grants os base s) :
    Quic.NextRxKeys.X86_64.Entry (nextPC base) t ∧ Quic.NextRxKeys.X86_64.Grants os (nextPC base) t := by
  obtain ⟨b,grant⟩ := g.next t (r.available e) r.args
  obtain ⟨lo,hi,al,valid⟩ := r.stackBounds e (n:=1704) (by decide)
  have labels := r.frame.constants e.inputs e.labels
  refine ⟨⟨r.pc,r.live,r.df,b.codeEnd,b.code,b.codeSeparate,b.codeValid,r.valid e,lo,hi,al,valid,
    ?_,?_,r.allowed e,b.roleValid,?_,b.hpValid,b.outValid,b.firstValid,b.expandValid⟩,grant⟩
  · rw [Quic.NextRxKeys.X86_64.bottom,r.sp,r.args]
    exact e.inputs.forNext (smaller e (n:=1704) (by decide)) (scratch e)
  · change Quic.ExpandLabel.collect t.mem.read (Quic.NextRxKeys.X86_64.pointers (nextPC base) t).pool 22 = _
    rw [r.args]
    exact labels.labels
  · change Quic.ExpandLabel.collect t.mem.read (Quic.NextRxKeys.X86_64.pointers (nextPC base) t).ku 7 = _
    rw [r.args]
    exact labels.update

theorem ReadyNext.visible (r : ReadyNext base s t) (q : ReadyNext base x y)
    (e : Entry base s) (f : Entry base x) (pub : Public s x) :
    Quic.NextRxKeys.X86_64.Public t y := by
  have ⟨_,c,_,role⟩ := pub
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  exact ⟨sp,r.owner.trans (c.trans q.owner.symm),ret,
    (r.roleEq e).trans (role.trans (q.roleEq f).symm)⟩

def AfterNext (base : Val) (s t u : Cpu) :=
  (u.ms = none ∧ u.rip = base+399 ∧ u.regs.rsp = work s ∧ u.regs.rbx = s.regs.rbx ∧
    saved s u ∧ Framed (bottom s) 1856 (pointers base s) s.mem.read u.mem.read) ∧ u.regs.rax = u.mem.readSize .q (s.regs.rbx+1640) ∧
    Quic.NextRxKeys.Post (low s 1704) 1712 (nextArgs (pointers base s)) t.mem.read u.mem.read

theorem ReadyNext.finish (r : ReadyNext base s t) (e : Entry base s) {log}
    (run : Quic.NextRxKeys.X86_64.RunTo os (nextPC base) t u log) : AfterNext base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  rw [Quic.NextRxKeys.X86_64.bottom,r.sp,r.args] at post
  have stable : ∀ a, high s a → ¬writable (pointers base s) a → u.mem.read a = t.mem.read a :=
    fun a f w => post.frame a (highAway e (n:=1704) (by decide) f) (fun h => w (e.inputs.allow (i:=1896) (k:=48) (by decide) (by decide) h))
  obtain ⟨saved,frame⟩ := r.advance e stable
  refine ⟨⟨live,pc.trans r.ret,?_,(congrArg Prod.fst regs).trans r.owner,saved,frame⟩,?_,post⟩
  · rw [sp,r.sp]
    change s.regs.rsp-144+8 = s.regs.rsp-136
    bv_omega
  · rw [ret,r.owner]
    symm
    apply read_word_unchanged
    intro i hi
    have span : Quic.ExpandLabel.Span (bottom s) 1856 (s.regs.rbx+1640) 8 :=
      Quic.DeriveKeys.slice (i:=1640) e.inputs.connection (by decide) (by decide) (Nat.le_refl _)
    apply post.frame _ (fun w => span.away hi (smaller e (n:=1704) (by decide) _ w))
    have pos := Quic.DeriveKeys.pos span.bound hi
    have conn : s.regs.rbx.toNat+2024 ≤ 2^64 := e.inputs.connection.bound
    have first : (s.regs.rbx+1640).toNat = s.regs.rbx.toNat+1640 :=
      Quic.DeriveKeys.pos conn (i:=1640) (by decide)
    have last : (s.regs.rbx+1896).toNat = s.regs.rbx.toNat+1896 := e.inputs.loc (i:=1896) (by decide)
    change ¬within (s.regs.rbx+1896) 48 (atByte (s.regs.rbx+1640) i)
    unfold within
    omega

theorem nextPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : ReadyNext base s t) (q : ReadyNext base x y) :
    ∃ log u v, Next os base t u log ∧ Next os base y v log ∧
      AfterNext base s t u ∧ AfterNext base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w⟩,⟨v,z⟩⟩ := Quic.NextRxKeys.X86_64.equalSustained os
    (nextPC base) t y l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w,q.finish f z⟩

end Quic.KeyUpdate.X86_64
