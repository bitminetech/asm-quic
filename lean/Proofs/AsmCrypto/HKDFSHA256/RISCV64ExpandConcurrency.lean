import Proofs.AsmCrypto.HKDFSHA256.RISCV64ExpandExecution

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline


structure ExpandInvocation (base : Addr) where
  state : CPU
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  caller : ExpandCall base state buffers prk info length

def ExpandInvocation.scope {base : Addr} (c : ExpandInvocation base) : BorrowScope :=
  c.buffers.scope (expandCode base)

def ExpandInvocation.Public {base : Addr} (a b : ExpandInvocation base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.reg 2#5 = b.state.reg 2#5 ∧ a.state.reg 1#5 = b.state.reg 1#5

end Crypto.HKDFSHA256.RISCV64
