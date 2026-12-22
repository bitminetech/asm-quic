import Expected.QuicDeriveSecretX86Outcome
import Expected.QuicInstallKeysX86Outcome
import Expected.QuicNextRxKeysX86Outcome

noncomputable section
namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)

def RunTo (os : OS) (link : LinkProfile) (base : Val) (s out : Cpu) (log : Trace) : Prop :=
  ∃ a t u v, Path base s log.initial a ∧ log.initial.length = 13 ∧
    Native.Entry link (hashPC base) a ∧ Native.countAt a = count s ∧
    Native.Run link (hashPC base) a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.setup u ∧ log.setup.length = 8 ∧
    Quic.ExpandLabel.X86_64.Entry os (expandPC base) u ∧
    Quic.ExpandLabel.X86_64.RunTo os (expandPC base) u v log.expand ∧
    Path base v log.final out ∧ log.final.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = s.regs.rcx + 32 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1536 (pointers s) (count s) s.mem.read out.mem.read

end Quic.DeriveSecret.X86_64

namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)

def RunTo (os : OS) (base : Val) (s out : Cpu) (log : Trace) : Prop :=
  ∃ a b c d, Path base s log.initial a ∧ log.initial.length ≤ 18 ∧
    Call os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 9 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = record (pointers base s) + 368 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1632 (pointers base s) s.mem.read out.mem.read

end Quic.InstallKeys.X86_64

namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)

def RunTo (os : OS) (base : Val) (s out : Cpu) (log : Trace) : Prop :=
  ∃ a b c d, Path base s log.initial a ∧ log.initial.length ≤ 18 ∧
    Update os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 12 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = s.mem.readSize .q (s.regs.rbx+1640) ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1712 (pointers base s) s.mem.read out.mem.read

end Quic.NextRxKeys.X86_64
