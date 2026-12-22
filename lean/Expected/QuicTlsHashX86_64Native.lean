import Expected.QuicTlsHashX86_64Trace
import Models.AsmCrypto.X86Execution

namespace Quic.TlsHash.X86_64.Native
open X86

def inside (p a : Val) (n : Nat) : Prop := a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n

def countAt (s : Cpu) := (s.mem.readSize .q (s.regs.rdi + 704 + 16)).toNat

/-- All entry facts concern the caller's initial machine and loaded regions.
The TLS allocation, private stack, return slot and mapped executable text
have their ordinary RAM permissions for the duration of the call. -/
structure Entry (link : LinkProfile) (base : Val) (s : Cpu) : Prop extends EntryConditions link base s where
  resume : canonical (base + 33) = true
  callerEnd : base.toNat + (image link).length ≤ 2^64
  tlsEnd : s.regs.rdi.toNat + 8168 ≤ 2^64
  shaLoaded : Crypto.X86_64.ImageLoaded (target link base) s.mem
  shaEnd : (target link base).toNat + Crypto.X86_64.image.size ≤ 2^64
  shaCanonical : ∀ p, inside p (target link base) Crypto.X86_64.image.size → canonical p = true
  shaSeparate : ∀ p, inside p (target link base) Crypto.X86_64.image.size →
    outside p (s.regs.rsp.toNat - 600) 608 ∧ outside p (s.regs.rdi + 616).toNat 32
  mapped : ∀ p, inside p base (image link).length ∨ inside p s.regs.rdi 8168 ∨
    inside p (s.regs.rsp - 600) 608 → canonical p = true

def steps (n : Nat) := 106 + 6*(n%64) + (if n%64 < 56 then 0 else 1) +
  3975*(n/64 + if n%64 < 56 then 1 else 2)

def Public (a b : Cpu) : Prop := PublicEquivalent a b ∧ countAt a = countAt b

def Run (link : LinkProfile) (base : Val) (s out : Cpu) (pre : List Observation)
    (body : List Crypto.X86_64.Event) (post : List Observation) : Prop :=
  ∃ a t, ObservedReplay link base s pre a ∧ pre.length = 10 ∧
    Crypto.X86_64.ObservedExecution (target link base) a body t ∧
    Crypto.X86_64.returnAt (target link base) body.length a = some t ∧
    body.length = steps (countAt s) ∧
    ObservedReplay link base t post out ∧ post.length = 8 ∧
    (∀ event ∈ pre ++ post, StackWordInCaller s.regs.rsp event.access) ∧
    (∀ event ∈ body, ∀ access ∈ event.2.2, ∀ i < access.bytes,
      let p := access.address + BitVec.ofNat 64 i
      if access.write then inside p (s.regs.rdi + 616) 32 ∨ inside p (s.regs.rsp - 600) 504
      else inside p (s.regs.rdi + 704) 7464 ∨ inside p (target link base) Crypto.X86_64.image.size ∨
        inside p (s.regs.rsp - 96) 8 ∨ inside p (s.regs.rsp - 600) 504) ∧
    out.rip = s.mem.readSize .q s.regs.rsp ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.ms = none ∧ out.regs.rax = 0 ∧ nonvolatile out = nonvolatile s ∧
    memoryBytes out.mem (s.regs.rdi + 616) 32 = (digest s.mem (s.regs.rdi + 704)).toList ∧
    (∀ p, outside p (s.regs.rdi + 616).toNat 32 →
      outside p (s.regs.rsp.toNat - 600) 600 → out.mem.read p = s.mem.read p)

def EqualAt (link : LinkProfile) (base : Val) : Prop :=
  ∀ a b, Entry link base a → Entry link base b → Public a b →
    ∃ pre body post x y, Run link base a x pre body post ∧ Run link base b y pre body post

end Quic.TlsHash.X86_64.Native
