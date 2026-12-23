import Expected.QuicUnprotectX86Entry

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.Unprotect.Registered

def Returned (s out : Cpu) (status : Val) :=
  out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
  nonvolatile out = nonvolatile s ∧ out.flags.df = false ∧
  out.regs.rax = status ∧ Post (bottom s) 1736 (pointers s) s.mem.read out.mem.read status

end Quic.Unprotect.X86_64
