import Proofs.QuicDeriveSecretX86Setup
namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

theorem bottomNat (e : Entry link base s) : (bottom s).toNat = s.regs.rsp.toNat-1528 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1528 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem Ready.low (r : Ready base s t u) : Quic.ExpandLabel.X86_64.bottom u = bottom s := by
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp,spillAddress,BitVec.sub_sub];rfl

theorem Ready.ret (r : Ready base s t u) :
    Quic.ExpandLabel.X86_64.returnPC u = base+76 := by
  rw [Quic.ExpandLabel.X86_64.returnPC,r.mem,r.sp]
  exact read_write_word _ _ _

theorem Ready.visible (r : Ready base s t u) {x y z : Cpu} (q : Ready base x y z)
    (pub : Public s x) : Quic.ExpandLabel.X86_64.Public u z := by
  unfold Quic.ExpandLabel.X86_64.Public
  rw [r.sp,q.sp,r.args,q.args,r.ret,q.ret,pub.2.2.2.2,spillAddress,spillAddress,pub.1]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.cell (r : Ready base s t u) (e : Entry link base s) (h : Resumed base s t)
    (a : Val) (f : stackFree s a) (d : ¬region (tls s) 616 32 a) :
    u.mem.read a = s.mem.read a := by
  rw [r.mem]
  refine (writeAway e _ _ a (n:=12) (by decide) (by decide) ?_).trans (h.frame a f d)
  have := e.stackLower
  unfold stackFree outside at f
  unfold outside
  omega

theorem Ready.hashed (r : Ready base s t u) (e : Entry link base s) (h : Resumed base s t) :
    Hashed (bottom s) 1536 (pointers s) (count s) s.mem.read u.mem.read := by
  refine ⟨?_,?_⟩
  · intro i hi
    have size := hi
    rw [(sizes _).1] at size
    have sep := tlsAway e (i:=616+i) (by omega)
    rw [r.mem]
    apply Eq.trans (writeAway e _ _ _ (n:=12) (by decide) (by decide) ?_) (h.source i hi)
    change outside (offset (tls s) (616+i)) _ _
    have := e.stackLower
    unfold stackFree outside at sep
    unfold outside
    omega
  · intro a f d
    apply r.cell e h
    · unfold within at f
      rw [bottomNat e] at f
      unfold stackFree outside
      omega
    · rintro ⟨i,hi,rfl⟩
      apply d
      change within _ _ (offset (pointers s).tls (616+i))
      rw [← contextAt]
      exact Quic.HkdfExtract.inside e.inputs.spans.context.bound hi

theorem Ready.entry (r : Ready base s t u) (e : Entry link base s) (g : Grants os base s)
    (h : Resumed base s t) : Quic.ExpandLabel.X86_64.Entry os (expandPC base) u := by
  have b := g.loaded u.mem (r.cell e h)
  have lo : u.regs.rsp.toNat = s.regs.rsp.toNat-96 := by
    rw [r.sp];exact slotNat e (by decide)
  have room := e.stackLower
  have upper := e.stackUpper
  have secret : u.regs.rdi = s.regs.rdi := congrArg Quic.ExpandLabel.Args.secret r.args
  have label : u.regs.rsi = s.regs.rsi := congrArg Quic.ExpandLabel.Args.label r.args
  have size : u.regs.rdx = s.regs.rdx := congrArg Quic.ExpandLabel.Args.labelLen r.args
  have ctx : u.regs.rcx = tls s+616 := congrArg Quic.ExpandLabel.Args.context r.args
  have cnt : u.regs.r8 = 32 := congrArg Quic.ExpandLabel.Args.contextLen r.args
  have len : u.regs.r9 = 32 := congrArg Quic.ExpandLabel.Args.length r.args
  have addr : u.regs.r10 = s.regs.rcx := congrArg Quic.ExpandLabel.Args.dst r.args
  have use {a : Val} (c : Quic.DeriveSecret.X86_64.clear s a) : Quic.ExpandLabel.X86_64.free u a := by
    refine ⟨?_,by rw [addr,len];exact c.2.2⟩
    have sep := c.1
    unfold stackFree outside at sep
    unfold Quic.ExpandLabel.X86_64.stackFree outside
    omega
  refine ⟨r.pc,r.live,r.df,b.extent,b.code,fun i hi => use (b.codeSeparate i hi),b.codeValid,
    ?_,by omega,by omega,?_,?_,?_,?_,?_,?_,b.copyEnd,b.copyLoaded,
    fun i hi => ⟨use (b.copySeparate i hi).1,(b.copySeparate i hi).2⟩,
    fun x hx i hi => use (b.bodiesFree x hx i hi),fun i hi => use (b.shaFree i hi),b.crypto⟩
  · rw [r.ret];exact e.codeValid 76 (by decide)
  · rw [r.low];exact g.area
  · rw [r.low,r.args];exact narrow e.inputs (by decide)
  · rw [secret];exact g.secret
  · rw [label,size];exact g.label
  · rw [ctx,cnt]
    intro i hi
    change i < 32 at hi
    apply e.tlsValid
    change ¬tlsFree s (offset (tls s) 616 + BitVec.ofNat 64 i)
    unfold tlsFree outside
    rw [Quic.MessageHash.addOffset,tlsNat e (by omega)]
    omega
  · rw [addr,len];exact g.dst

end Quic.DeriveSecret.X86_64
