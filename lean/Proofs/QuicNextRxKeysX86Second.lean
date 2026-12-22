import Proofs.QuicNextRxKeysX86First
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}


theorem Second.lowEq (r : Second base s t) : Quic.DeriveKeys.X86_64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.X86_64.bottom,r.sp,spillAddress,BitVec.sub_sub];rfl

theorem Second.addr (r : Second base s t) : t.regs.rsi = dst (pointers base s) :=
  congrArg Quic.DeriveKeys.Args.dst r.params

theorem Second.staged (r : Second base s t) :
    Staged (bottom s) 1712 (pointers base s) s.mem.read t.mem.read := ⟨r.secret,r.frame⟩

theorem Second.entry (r : Second base s t) (e : Entry base s) (g : Grants os base s) :
    Quic.DeriveKeys.X86_64.Entry (childPC base) t ∧ Quic.DeriveKeys.X86_64.Grants os (childPC base) t := by
  obtain ⟨image,rights⟩ := g.loaded t (r.cell e) r.sp r.params
  have lo : t.regs.rsp.toNat = s.regs.rsp.toNat-176 := by
    rw [r.sp];exact slotNat e (by decide)
  have room := e.stackLower
  have upper := e.stackUpper
  have far (a : Val) (outside' : stackFree s a) : Quic.DeriveKeys.X86_64.stackFree t a := by
    unfold Quic.DeriveKeys.X86_64.stackFree
    unfold stackFree at outside'
    unfold outside at *
    omega
  refine ⟨⟨r.pc,r.live,r.df,g.extent,image,?_,g.codeValid,?_,by omega,by omega,?_,?_,?_,?_,
    g.expandValid⟩,rights⟩
  · intro i hi
    have sep := g.codeFree i hi
    refine ⟨far _ sep.1,?_⟩
    rw [r.addr]
    exact sep.2
  · rw [r.ret];exact e.codeValid 82 (by decide)
  · have := e.stackAlign
    omega
  · exact fun a h => e.stackValid a (fun free => h (far _ free))
  · rw [r.lowEq,r.params]
    apply e.inputs.second (by decide)
    change Quic.ExpandLabel.Span (bottom s) 1536 (tmp s) 32
    refine ⟨(scratch e).bound,?_⟩
    unfold within
    rw [tmpNat e,bottomNat e]
    intros
    omega
  · rw [r.params]
    refine Eq.trans ?_ e.labels
    apply Quic.ExpandLabel.collect_eq
    intro i hi
    exact r.frame _ (e.inputs.labels.away hi)

theorem Second.visible {x y : Cpu} (r : Second base s t) (q : Second base x y)
    (pub : Public s x) : Quic.DeriveKeys.X86_64.Public t y := by
  have same : pointers base s = pointers base x := by simp only [pointers,tmp,pub.1,pub.2.1]
  have eq := r.params.trans ((congrArg derive same).trans q.params.symm)
  refine ⟨?_,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,
    r.ret.trans q.ret.symm⟩
  rw [r.sp,q.sp,spillAddress,spillAddress,pub.1]

theorem Second.finish (r : Second base s t) (e : Entry base s) {log}
    (run : Quic.DeriveKeys.X86_64.RunTo os (childPC base) t u log) :
    Returned base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,_,regs,post⟩ := run
  rw [r.lowEq,r.params] at post
  have owner : u.regs.rbx = t.regs.rbx := congrArg Prod.fst regs
  have safe (n : Nat) (fit : n ≤ 6) :
      u.mem.readSize .q (spillAddress s n) = t.mem.readSize .q (spillAddress s n) := by
    apply read_word_unchanged
    intro j hj
    have loc := slotByte e (n:=n) (by omega) hj
    have room := e.stackLower
    apply post.frame
    · unfold within
      rw [bottomNat e]
      omega
    · rw [Quic.DeriveKeys.length]
      intro bad
      apply e.inputs.output.apart _ bad
      unfold within
      rw [bottomNat e]
      omega
  refine ⟨live,⟨fun i hi => (safe _ hi).trans (r.stack.1 i hi),?_⟩,
    owner.trans r.owner,pc.trans r.ret,?_,r.staged.keys (by decide) post⟩
  · have eq := safe 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    exact eq.trans r.stack.2
  · rw [sp,r.sp]
    change s.regs.rsp - 176 + 8 = _
    bv_omega

theorem secondPair {x y : Cpu} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : Second base s t) (q : Second base x y) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧ Returned base s u ∧ Returned base x v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,_⟩,⟨v,z,_⟩⟩ :=
    Quic.DeriveKeys.X86_64.equalSustained os (childPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w,q.finish f z⟩

end Quic.NextRxKeys.X86_64
