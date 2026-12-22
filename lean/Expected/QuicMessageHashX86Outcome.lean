import Expected.QuicMessageHashX86Entry

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

structure Trace where
  prefixEvents : List Event
  beforeHash : List Observation
  sha : List Crypto.X86_64.Event
  afterHash : List Observation
  suffixEvents : List Event

def Run (link : LinkProfile) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ a t out, Path base s log.prefixEvents a ∧ log.prefixEvents.length = 9 ∧
    Native.Entry link (hashPC base) a ∧ Native.countAt a = count s ∧
    Native.Run link (hashPC base) a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.suffixEvents out ∧ log.suffixEvents.length = 55 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    nonvolatile out = nonvolatile s ∧
    Effect s.mem.read out.mem.read (tls s) (count s) ∧
    (∀ p, stackFree s p → ¬region (tls s) 616 32 p → ¬region (tls s) 720 44 p →
      out.mem.read p = s.mem.read p)

def EqualAt (link : LinkProfile) (base : Val) : Prop :=
  ∀ s t, Entry link base s → Entry link base t → Public s t →
    ∃ log, Run link base s log ∧ Run link base t log

end Quic.MessageHash.X86_64
