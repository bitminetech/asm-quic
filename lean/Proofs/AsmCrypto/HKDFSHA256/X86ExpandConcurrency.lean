import Proofs.AsmCrypto.HKDFSHA256.X86ExpandExecution
import Proofs.AsmCrypto.HMACSHA256.X86Scheduling

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

structure ExpandInvocation (base : Val) where
  state : Cpu
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  authority : Authority
  caller : ExpandCall base authority state buffers prk info length
  rights : ScopedAuthority (buffers.scope (expandCode base)) authority

def ExpandInvocation.scope {base : Val} (c : ExpandInvocation base) : BorrowScope :=
  c.buffers.scope (expandCode base)

def ExpandInvocation.Public {base : Val} (a b : ExpandInvocation base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.regs.get .rsp = b.state.regs.get .rsp ∧
    a.state.mem.readSize .q (a.state.regs.get .rsp) = b.state.mem.readSize .q (b.state.regs.get .rsp)

end Crypto.HKDFSHA256.X86_64
