import Proofs.QuicMessageHashAlignment
import Proofs.QuicMessageHashX86Header

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}


theorem unaligned (a : Val) (f : Flags) (b : Bool) :
    Cc.ne.eval (Flags.logic .b (((a+732) ||| (a+616)) &&& 7) b f) = true := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]
  exact nonzeroAlignment a

structure Moving (base : Val) (s u t : Cpu) (n : Nat) : Prop where
  pc : t.rip = base+119
  live : t.ms = none
  bp : tls t = tls s
  sp : t.regs.rsp = s.regs.rsp - 104
  df : t.flags.df = false
  src : t.regs.rsi = offset (tls s) (616+n)
  dst : t.regs.rdi = offset (tls s) (732+n)
  left : t.regs.rcx = BitVec.ofNat 64 (32-n)
  copied : Progress (tls s) (transcript s) u.mem.read t.mem.read (4+n)

def setupLog (base : Val) := [(⟨base+50,7,[]⟩ : Event),
  (⟨base+57,7,[]⟩ : Event),
  (⟨base+64,5,[]⟩ : Event),
  (⟨base+69,3,[]⟩ : Event),
  (⟨base+72,3,[]⟩ : Event),
  (⟨base+75,3,[]⟩ : Event),
  (⟨base+78,2,[]⟩ : Event),
  (⟨base+116,3,[]⟩ : Event)]

theorem branch (e : Entry link base s) (t72 : Cpu)
    (code : readsImage t72.mem.read base x86Image)
    (pc72 : t72.rip = base+72) (live : t72.ms = none)
    (args : t72.regs.rcx = tls s + 732 ∧ t72.regs.rsi = tls s + 616) :
    ∃ v, Path base t72 [⟨base+72,3,[]⟩,⟨base+75,3,[]⟩,⟨base+78,2,[]⟩,⟨base+116,3,[]⟩] v ∧
      v.rip = base+119 ∧ v.ms = none ∧ tls v = tls t72 ∧ v.regs.rsp = t72.regs.rsp ∧
      v.flags.df = t72.flags.df ∧ v.regs.rsi = t72.regs.rsi ∧ v.regs.rdi = t72.regs.rdi ∧
      v.regs.rcx = t72.regs.rdx ∧ v.mem = t72.mem := by
  have h72 := single72 (s:=t72) code pc72 live
  let t75 := op72 t72
  have pc75 : t75.rip = base+75 := by
    change t72.rip + 3 = _
    rw [pc72,BitVec.add_assoc];rfl
  have h75 := single75 (s:=t75) code pc75 live
  let t78 := op75 t75
  have pc78 : t78.rip = base+78 := by
    change t75.rip + 3 = _
    rw [pc75,BitVec.add_assoc];rfl
  have taken : Cc.ne.eval t78.flags = true := by
    change Cc.ne.eval (Flags.logic .b ((t72.regs.rcx ||| t72.regs.rsi) &&& 7) t75.undefBit.1 t75.flags) = true
    rw [args.1,args.2]
    exact unaligned _ _ _
  have valid : canonical (t78.rip+2#64+36#64) = true := by
    rw [pc78,BitVec.add_assoc,BitVec.add_assoc]
    exact e.codeValid 116 (by decide)
  have h78 := single78 (s:=t78) code pc78 live taken valid
  let t116 := op78 t78
  have pc116 : t116.rip = base+116 := by
    change t78.rip + 2 + 36 = _
    rw [pc78,BitVec.add_assoc,BitVec.add_assoc];rfl
  have h116 := single116 (s:=t116) code pc116 live
  let t119 := op116 t116
  have pc119 : t119.rip = base+119 := by
    change t116.rip + 3 = _
    rw [pc116,BitVec.add_assoc];rfl
  exact ⟨t119,h72.trans (h75.trans (h78.trans h116)),pc119,live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem prepare (t50 : Cpu) (code : readsImage t50.mem.read base x86Image)
    (pc50 : t50.rip = base+50) (live : t50.ms = none) :
    ∃ v, Path base t50 [⟨base+50,7,[]⟩,⟨base+57,7,[]⟩,⟨base+64,5,[]⟩,⟨base+69,3,[]⟩] v ∧
      v.rip = base+72 ∧ v.ms = none ∧ tls v = tls t50 ∧ v.regs.rsp = t50.regs.rsp ∧
      v.flags.df = t50.flags.df ∧ v.regs.rsi = tls t50 + 616 ∧ v.regs.rdi = tls t50 + 732 ∧
      v.regs.rdx = 32 ∧ v.regs.rcx = tls t50 + 732 ∧ v.mem = t50.mem := by
  have h50 := single50 (s:=t50) code pc50 live
  let t57 := op50 t50
  have pc57 : t57.rip = base+57 := by
    change t50.rip + 7 = _
    rw [pc50,BitVec.add_assoc];rfl
  have h57 := single57 (s:=t57) code pc57 live
  let t64 := op57 t57
  have pc64 : t64.rip = base+64 := by
    change t57.rip + 7 = _
    rw [pc57,BitVec.add_assoc];rfl
  have h64 := single64 (s:=t64) code pc64 live
  let t69 := op64 t64
  have pc69 : t69.rip = base+69 := by
    change t64.rip + 5 = _
    rw [pc64,BitVec.add_assoc];rfl
  have h69 := single69 (s:=t69) code pc69 live
  let t72 := op69 t69
  have pc72 : t72.rip = base+72 := by
    change t69.rip + 3 = _
    rw [pc69,BitVec.add_assoc];rfl
  exact ⟨t72,h50.trans (h57.trans (h64.trans h69)),pc72,live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem setupFrom (e : Entry link base s) (r : Resumed base s u) (t50 : Cpu)
    (pc50 : t50.rip = base + 50) (live : t50.ms = none) (bp : tls t50 = tls s)
    (sp : t50.regs.rsp = s.regs.rsp - 104) (df : t50.flags.df = false)
    (p : Progress (tls s) (transcript s) u.mem.read t50.mem.read 4) :
    ∃ t, Path base t50 (setupLog base) t ∧ Moving base s u t 0 := by
  have code := imageDuring (t:=t50) e r p (by decide)
  obtain ⟨a,front,pcA,runA,bpA,spA,dfA,srcA,dstA,len,test,memA⟩ := prepare t50 code pc50 live
  rw [bp] at srcA dstA test
  obtain ⟨v,q,pc,run,tlsV,spV,dfV,src,dst,left,mem⟩ :=
    branch e a (by rwa [memA]) pcA runA ⟨test,srcA⟩
  refine ⟨v,front.trans q,pc,run,tlsV.trans (bpA.trans bp),spV.trans (spA.trans sp),
    dfV.trans (dfA.trans df),src.trans srcA,dst.trans dstA,left.trans len,?_⟩
  rw [mem,memA]
  exact p

theorem setup (e : Entry link base s) (r : Resumed base s u) :
    ∃ t, Path base u (headerLog base (tls s) ++ setupLog base) t ∧ Moving base s u t 0 := by
  obtain ⟨pre,p,pc⟩ := headerPath e r
  obtain ⟨t,q,h⟩ := setupFrom e r (headerState u) pc r.running r.bp r.sp r.forward p
  exact ⟨t,pre.trans q,h⟩

#print axioms setup
end Quic.MessageHash.X86_64
