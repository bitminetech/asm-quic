import Proofs.QuicExpandLabelX86Equal
import Proofs.QuicDeriveSecretX86Grants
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

variable {log : Quic.ExpandLabel.X86_64.Trace}

theorem Ready.endCall (r : Ready base s t u) (e : Entry link base s)
    (h : Resumed base s t)
    (done : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) u v log) :
    Written base s v ∧ v.regs.rax = s.regs.rcx+32 ∧
      Post (bottom s) 1536 (pointers s) (count s) s.mem.read v.mem.read := by
  obtain ⟨x,y,_,_,_,exit,_⟩ := done
  obtain ⟨sp,pc,live,_,_,ret,post⟩ := exit
  have addr : u.regs.r10 = s.regs.rcx := congrArg Quic.ExpandLabel.Args.dst r.args
  have len : u.regs.r9 = 32 := congrArg Quic.ExpandLabel.Args.length r.args
  rw [addr,len] at ret
  rw [r.low,r.args] at post
  have outcome := commit e.inputs (r.hashed e h) (by decide) post
  have savedAt (n : Nat) (fit : n ≤ 6) :
      v.mem.readSize .q (spillAddress s n) = t.mem.readSize .q (spillAddress s n) := by
    have room := e.stackLower
    have upper := e.stackUpper
    have eq : v.mem.readSize .q (spillAddress s n) = u.mem.readSize .q (spillAddress s n) := by
      apply read_word_unchanged
      intro j hj
      have pos := slotByte e (n:=n) (by omega) hj
      apply post.2
      · unfold within
        rw [bottomNat e]
        omega
      · intro bad
        apply e.inputs.spans.output.apart _ bad
        unfold within
        rw [bottomNat e]
        omega
    rw [eq,r.mem,read_other_word e _ _ (by omega) (by decide) (by omega)]
  refine ⟨⟨?_,live,pc.trans r.ret,?_,?_,?_⟩,ret,outcome⟩
  · intro i hi
    have fit : i < 91 := by rwa [imageLength] at hi
    have free := (e.codeSeparate i fit).1
    have sep := (e.codeSeparate i fit).2
    refine (outcome.frame _ ?_ ?_ (e.outFree i fit)).trans (e.code i hi)
    · unfold stackFree outside at free
      unfold within
      rw [bottomNat e]
      omega
    · change ¬within (tls s+616) 32 (offset base i)
      unfold tlsFree outside at sep
      unfold within
      rw [show (tls s+616).toNat = (tls s).toNat+616 from tlsNat e (i:=616) (by decide)]
      omega
  · rw [sp,r.sp]
    change s.regs.rsp - 96 + 8 = _
    bv_omega
  · intro i hi
    exact (savedAt _ hi).trans (h.stack.1 i hi)
  · have eq := savedAt 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    exact eq.trans h.stack.2

theorem pair (os : OS) (base : Val) (s t : Cpu) (e : Quic.ExpandLabel.X86_64.Entry os base s)
    (f : Quic.ExpandLabel.X86_64.Entry os base t) (pub : Quic.ExpandLabel.X86_64.Public s t) :
    ∃ trace a b, Quic.ExpandLabel.X86_64.RunTo os base s a trace ∧
      Quic.ExpandLabel.X86_64.RunTo os base t b trace := by
  obtain ⟨trace,⟨x,y,a,h⟩,⟨p,q,b,g⟩⟩ := Quic.ExpandLabel.X86_64.equal os base s t e f pub
  exact ⟨trace,a,b,⟨x,y,h⟩,⟨p,q,g⟩⟩

end Quic.DeriveSecret.X86_64
