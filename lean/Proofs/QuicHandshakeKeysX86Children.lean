import Proofs.QuicHandshakeKeysX86Resident
namespace Quic.HandshakeKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}

theorem samePointers (pub : Public s x) (base : Val) : pointers base s = pointers base x := by
  obtain ⟨sp,c,_,block,_,_⟩ := pub
  simp only [pointers,c,block]

structure Prepared (base : Val) (s t : Cpu) (ra : Nat) : Prop extends Resident base s t where
  sp : t.regs.rsp = spillAddress s 12
  ret : returnPC t = offset base ra
  inside : ra < 191

theorem Prepared.available (r : Prepared base s t ra) : Available base s t :=
  ⟨r.frame,r.sp,r.owner,r.block⟩

theorem Prepared.room (r : Prepared base s t ra) (e : Entry base s) :
    t.regs.rsp.toNat = s.regs.rsp.toNat-96 := by rw [r.sp];exact slotNat e (by decide)

theorem Prepared.stackBounds (r : Prepared base s t ra) (e : Entry base s)
    {n : Nat} (fit : n ≤ 1624) : n ≤ t.regs.rsp.toNat ∧ t.regs.rsp.toNat + 8 ≤ 2^64 ∧
    t.regs.rsp.toNat % 16 = 8 ∧
    ∀ a, ¬outside a (t.regs.rsp.toNat-n) (n+8) → canonical a = true := by
  have := e.stackLower
  have := e.stackUpper
  have := e.stackAlign
  rw [r.room e]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro a f
  apply e.stackValid
  unfold stackFree outside
  unfold outside at f
  omega

theorem Prepared.valid (r : Prepared base s t ra) (e : Entry base s) :
    canonical (returnPC t) = true := by rw [r.ret];exact e.codeValid ra r.inside

theorem Prepared.public (r : Prepared base s t ra) (q : Prepared base x y ra)
    (pub : Public s x) : t.regs.rsp = y.regs.rsp ∧ returnPC t = returnPC y :=
  ⟨by rw [r.sp,q.sp,spillAddress,spillAddress,pub.1],r.ret.trans q.ret.symm⟩

def Resumed (base : Val) (s u : Cpu) (ra : Nat) :=
  Resident base s u ∧ u.rip = offset base ra ∧ u.regs.rsp = s.regs.rsp-88

theorem Prepared.resume (r : Prepared base s t ra) (e : Entry base s)
    (live : u.ms = none) (pc : u.rip = returnPC t) (sp : u.regs.rsp = t.regs.rsp+8)
    (regs : nonvolatile u = nonvolatile t) (forward : u.flags.df = false)
    (stable : ∀ a, high s a → ¬writable (pointers base s) a → u.mem.read a = t.mem.read a) :
    Resumed base s u ra := by
  obtain ⟨saved,frame⟩ := r.advance e stable
  have owner : u.regs.rbx = t.regs.rbx := congrArg Prod.fst regs
  have block : tls u = tls t := congrArg (fun x => x.2.1) regs
  refine ⟨⟨live,forward,saved,owner.trans r.owner,block.trans r.block,frame⟩,pc.trans r.ret,?_⟩
  rw [sp,r.sp]
  change s.regs.rsp-96+8 = _
  bv_omega

theorem highAway (e : Entry base s) {n : Nat} (fit : n ≤ 1624)
    (f : high s a) : ¬within (low s n) (n+8) a := by
  have := e.stackLower
  unfold within
  rw [lower e fit]
  unfold high at f
  omega

structure Ready (base : Val) (s t : Cpu) (d : Side) (ra : Nat) : Prop extends Prepared base s t ra where
  pc : t.rip = secretPC base
  args : Quic.DeriveSecret.X86_64.pointers t = derive (pointers base s) d

theorem Ready.entry (r : Ready base s t d ra) (e : Entry base s) (g : Grants os link base s) :
    Quic.DeriveSecret.X86_64.Entry link (secretPC base) t ∧
      Quic.DeriveSecret.X86_64.Grants os (secretPC base) t := by
  obtain ⟨b,grant⟩ := g.secrets t r.available d r.args
  obtain ⟨lo,hi,al,valid⟩ := r.stackBounds e (n:=1528) (by decide)
  refine ⟨⟨r.pc,r.live,r.df,b.codeEnd,b.code,b.codeSeparate,b.codeValid,r.valid e,lo,hi,al,valid,
    ?_,?_,b.aligned,b.layout,b.tlsValid,?_,b.outFree,b.hashImage,b.hashEnd,b.hashValid,
    b.hashSeparate,b.shaLoaded,b.shaEnd,b.shaCanonical,b.shaSeparate⟩,grant⟩
  · change t.regs.rsp.toNat+8 ≤ (tls t).toNat ∨ (tls t).toNat+8168 ≤ t.regs.rsp.toNat-1528
    rw [r.block,r.room e]
    have := e.stackLower
    have := e.separate
    omega
  · change (tls t).toNat+8168 ≤ 2^64
    rw [r.block];exact e.inputs.tls.bound
  · rw [Quic.DeriveSecret.X86_64.bottom,r.sp,r.args]
    exact e.inputs.secrets (smaller e (n:=1528) (by decide)) d

theorem Ready.visible (r : Ready base s t d ra) (q : Ready base x y d ra)
    (e : Entry base s) (f : Entry base x) (pub : Public s x) :
    Quic.DeriveSecret.X86_64.Public t y := by
  have ⟨_,_,_,block,size,_⟩ := pub
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  refine ⟨sp,r.block.trans (block.trans q.block.symm),ret,
    (r.countEq e).trans (size.trans (q.countEq f).symm),?_⟩
  rw [r.args,q.args,samePointers pub]

def AfterSecret (base : Val) (s t u : Cpu) (d : Side) (ra : Nat) :=
  Resumed base s u ra ∧ Quic.DeriveSecret.Post (low s 1528) 1536 (derive (pointers base s) d)
    (count s) t.mem.read u.mem.read

theorem Ready.finish (r : Ready base s t d ra) (e : Entry base s) {log}
    (run : Quic.DeriveSecret.X86_64.RunTo os link (secretPC base) t u log)
    (df : u.flags.df = false) : AfterSecret base s t u d ra := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,_,regs,post⟩ := run
  have len : Quic.DeriveSecret.X86_64.count t = count s := r.countEq e
  rw [Quic.DeriveSecret.X86_64.bottom,r.sp,r.args,len] at post
  refine ⟨r.resume e live pc sp regs df ?_,post⟩
  intro a f w
  apply post.frame a (highAway e (n:=1528) (by decide) f) (fun h => w (.inl (.inl (.inl h))))
  intro h
  apply w
  left;left;right
  change within (buffer (pointers base s) d) 32 a at h
  have := slotLoc e.inputs d
  have := slotBounds d
  have := (locations e.inputs).secret
  unfold within at *
  omega

theorem secretPair (e : Entry base s) (f : Entry base x)
    (g : Grants os link base s) (j : Grants os link base x) (pub : Public s x)
    (r : Ready base s t d ra) (q : Ready base x y d ra) :
    ∃ log u v, Secret os link base t u log ∧ Secret os link base y v log ∧
      AfterSecret base s t u d ra ∧ AfterSecret base x y v d ra := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.DeriveSecret.X86_64.equalSustained os link
    (secretPC base) t y l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi,q.finish f z zi⟩

end Quic.HandshakeKeys.X86_64
