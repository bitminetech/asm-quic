import Expected.QuicPeerIDOkX86Entry

namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

structure Log where
  start : List Event
  copy : List Quic.Copy.X86_64.Event
  afterCopy : List Event
  sha : List Crypto.X86_64.Event
  compareArgs : List Event
  comparison : List Quic.BytesIs.X86_64.Event
  finish : List Event

def Returned (s out : Cpu) :=
  out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧ out.ms = none ∧
  nonvolatile out = nonvolatile s ∧ out.flags.df = false ∧
  out.regs.rax = result s.mem.read (tls s) (size s) (extent s) ∧
  (∀ p, outside p (s.regs.rsp.toNat-856) 856 → out.mem.read p = s.mem.read p)

def Run (win : Bool) (base : Val) (s : Cpu) (log : Log) :=
  ∃ a b c d f g out,
    Path base s log.start a ∧ log.start.length ≤ 32 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.copy a b ∧ log.copy.length ≤ 132 ∧
    Path base b log.afterCopy c ∧ log.afterCopy.length ≤ 9 ∧
    (if size s ≤ 42 then log.sha = [] ∧ d = c
     else Crypto.X86_64.ObservedExecution (shaPC win base) c log.sha d ∧
       Crypto.X86_64.returnAt (shaPC win base) log.sha.length c = some d ∧
       log.sha.length = Native.steps (size s)) ∧
    Path base d log.compareArgs f ∧ log.compareArgs.length ≤ 11 ∧
    Quic.BytesIs.X86_64.Invocation (comparePC base) (equalPC base) log.comparison f g ∧
    log.comparison.length ≤ 461 ∧
    Path base g log.finish out ∧ log.finish.length = 9 ∧ Returned s out

def EqualAt (win : Bool) (base : Val) :=
  ∀ s t, Entry win base s → Entry win base t → Public s t →
    ∃ log, Run win base s log ∧ Run win base t log

end Quic.PeerIDOk.X86_64
