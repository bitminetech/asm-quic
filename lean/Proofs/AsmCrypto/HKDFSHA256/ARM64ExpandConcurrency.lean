import Proofs.AsmCrypto.HKDFSHA256.ARM64ExpandExecution

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (Addr)

structure ExpandInvocation (base : Addr) where
  state : Arm64.State
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  caller : ExpandCall base state buffers prk info length

def ExpandInvocation.scope {base : Addr} (c : ExpandInvocation base) : BorrowScope :=
  c.buffers.scope (expandCode base)

def ExpandInvocation.Public {base : Addr} (a b : ExpandInvocation base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.sp = b.state.sp ∧ a.state.readReg64 .lr = b.state.readReg64 .lr

end Crypto.HKDFSHA256.ARM64
