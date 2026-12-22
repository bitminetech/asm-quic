import Proofs.QuicNextRxKeysX86Resident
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


theorem First.lowEq (r : First base s t) : Quic.ExpandLabel.X86_64.bottom t = low s := by
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp,spillAddress,BitVec.sub_sub];rfl

theorem First.addr (r : First base s t) :
    t.regs.r10 = tmp s := congrArg Quic.ExpandLabel.Args.dst r.params

theorem First.len (r : First base s t) : t.regs.r9.toNat = 32 :=
  congrArg (fun z : Quic.ExpandLabel.Args => z.length.toNat) r.params

theorem smaller (e : Entry base s) (a : Val) (w : within (low s) 1440 a) : within (bottom s) 1712 a := by
  have := e.stackLower
  unfold within at *
  rw [bottomNat e]
  rw [lowNat e] at w
  omega

theorem scratch (e : Entry base s) : Quic.ExpandLabel.Span (low s) 1440 (tmp s) 32 := by
  have := e.stackLower
  have := e.stackUpper
  constructor
  · rw [tmpNat e];omega
  · unfold within
    rw [tmpNat e,lowNat e]
    intros
    omega

theorem First.entry (r : First base s t) (e : Entry base s) (g : Grants os base s) : Quic.ExpandLabel.X86_64.Entry os (expandPC base) t := by
  have b := g.images t.mem (r.cell e)
  have lo : t.regs.rsp.toNat = s.regs.rsp.toNat-176 := by
    rw [r.sp];exact slotNat e (by decide)
  have room := e.stackLower
  have upper := e.stackUpper
  have src : t.regs.rdi = source (pointers base s) s.mem.read := congrArg Quic.ExpandLabel.Args.secret r.params
  have label : t.regs.rsi = base+18111 := congrArg Quic.ExpandLabel.Args.label r.params
  have sz : t.regs.rdx = 7 := congrArg Quic.ExpandLabel.Args.labelLen r.params
  have cnt : t.regs.r8 = 0 := congrArg Quic.ExpandLabel.Args.contextLen r.params
  have use {a : Val} (c : clear s a) : Quic.ExpandLabel.X86_64.free t a := by
    refine ⟨?_,?_⟩
    · have sep := c.1
      unfold stackFree outside at sep
      unfold Quic.ExpandLabel.X86_64.stackFree outside
      omega
    · rw [r.addr,r.len]
      exact fun d => (off e).mp c.1 (e.inputs.scratch _ d)
  refine ⟨r.pc,r.live,r.df,b.extent,b.code,fun i hi => use (b.codeSeparate i hi),b.codeValid,
    ?_,by omega,by omega,?_,?_,?_,?_,?_,?_,b.copyEnd,b.copyLoaded,
    fun i hi => ⟨use (b.copySeparate i hi).1,(b.copySeparate i hi).2⟩,
    fun x hx i hi => use (b.bodiesFree x hx i hi),fun i hi => use (b.shaFree i hi),b.crypto⟩
  · rw [r.ret]
    exact e.codeValid 65 (by decide)
  · rw [r.lowEq];exact g.area
  · rw [r.lowEq,r.params];exact e.inputs.first (smaller e) (scratch e)
  · rw [src];exact g.secret
  · rw [label,sz];exact g.label
  · rw [cnt]; simp
  · rw [r.addr,r.len]
    intro i hi
    exact e.stackValid _ (fun far => (off e).mp far
      (e.inputs.scratch _ (Quic.HkdfExtract.inside (scratch e).bound hi)))


theorem First.visible (r : First base s t) {x y : Cpu} (q : First base x y)
    (pub : Public s x) : Quic.ExpandLabel.X86_64.Public t y := by
  obtain ⟨sp,c,_,v⟩ := pub
  have same : pointers base s = pointers base x := by simp only [pointers,tmp,c,sp]
  rw [wordRead,wordRead] at v
  have roleEq : role (pointers base s) s.mem.read = role (pointers base x) x.mem.read := v
  unfold Quic.ExpandLabel.X86_64.Public
  rw [r.sp,q.sp,r.params,q.params,r.ret,q.ret,spillAddress,spillAddress,sp,
    expand,expand,source,source,roleEq,same]
  exact ⟨rfl,rfl,rfl⟩

theorem First.finish (r : First base s t) (e : Entry base s)
    {log} (h : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log) : Middle base s u := by
  obtain ⟨x,y,_,_,_,exit,_⟩ := h
  obtain ⟨sp,pc,live,regs,df,_,post⟩ := exit
  rw [r.lowEq,r.params] at post
  have src : u.regs.rbx = t.regs.rbx := congrArg Prod.fst regs
  have done := stage e.inputs e.update r.frame
    (fun a w => smaller e a ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left (by decide : 1432 ≤ 1440) _)⟩) post
  have same (n : Nat) (hn : n ≤ 6) :
      u.mem.readSize .q (spillAddress s n) = t.mem.readSize .q (spillAddress s n) := by
    apply read_word_unchanged
    intro j hj
    have loc := slotByte e (n:=n) (by omega) hj
    have room := e.stackLower
    apply post.2
    · unfold within;rw [lowNat e];omega
    · change ¬within (tmp s) 32 _
      unfold within;rw [tmpNat e];omega
  refine ⟨⟨live,df,⟨fun i hi => (same _ hi).trans (r.stack.1 i hi),?_⟩,
    src.trans r.owner,done.frame⟩,pc.trans r.ret,?_,done.secret⟩
  · have eq := same 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    exact eq.trans r.stack.2
  · rw [sp,r.sp]
    change s.regs.rsp - 176 + 8 = _
    bv_omega

theorem firstPair {x y : Cpu} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : First base s t) (q : First base x y) :
    ∃ log u v, Update os base t u log ∧ Update os base y v log ∧ Middle base s u ∧ Middle base x v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨w,z,u,left⟩,⟨m₁,n,v,right⟩⟩ := Quic.ExpandLabel.X86_64.equal os (expandPC base) t y l m (r.visible q pub)
  have i : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log := ⟨w,z,left⟩
  have p : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) y v log := ⟨m₁,n,right⟩
  exact ⟨log,u,v,⟨l,i⟩,⟨m,p⟩,r.finish e i,q.finish f p⟩

end Quic.NextRxKeys.X86_64
