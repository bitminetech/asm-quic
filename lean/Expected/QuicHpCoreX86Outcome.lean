import Expected.QuicHpCoreX86Grants
import Expected.QuicHpCoreOutcome

namespace Quic.HpCore.X86_64
open X86 Quic.TlsHash.X86_64
open Crypto.Baseline (Authority)
open Crypto.AES128CTR.X86_64 (CtrNativeRun)
open Quic.HeapFree.Registered (Event)

structure Trace where
  pre : List Event
  aes : List Crypto.X86_64.Event
  tail : List Event

def RunTo (os : OS) (base : Val) (s out : Cpu) (auth : Authority) (log : Trace) :=
  (∃ t u, Path base s log.pre t ∧ log.pre.length = 23 ∧
    CtrNativeRun (childPC os base) auth t log.aes u ∧ log.aes.length ≤ aesLimit ∧
    Path base u log.tail out ∧ log.tail.length = 14) ∧
  out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
  nonvolatile out = nonvolatile s ∧ out.flags.df = false ∧ out.regs.rax = 0 ∧
  Post (bottom s) 1624 (pointers s) s.mem.read out.mem.read

def Run (os : OS) (base : Val) (s : Cpu) (auth : Authority) (log : Trace) :=
  ∃ out, RunTo os base s out auth log

def EqualAt (os : OS) (base : Val) :=
  ∀ s t l r, Entry os base s ∧ Grants os base s l →
    Entry os base t ∧ Grants os base t r → Public s t →
    ∃ trace, Run os base s l trace ∧ Run os base t r trace

end Quic.HpCore.X86_64
