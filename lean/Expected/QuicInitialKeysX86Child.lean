import Expected.QuicInitialDeriveX86Outcome
namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)


def RunTo (os : OS) (base : Val) (s out : Cpu) (log : Trace) :=
  ∃ a b c, Start os base s log.front a ∧
    SideRun os base a b log.client ∧ SideRun os base b c log.server ∧
    Path base c log.restore out ∧ log.restore.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
    out.regs.rax = s.regs.rdi+96 ∧ nonvolatile out = nonvolatile s ∧
    out.flags.df = false ∧
    Post (bottom s) 1936 (pointers base s) (count s) s.mem.read out.mem.read

end Quic.InitialDerive.X86_64
