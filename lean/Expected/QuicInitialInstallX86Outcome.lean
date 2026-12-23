import Expected.QuicInitialInstallX86Grants
import Expected.QuicInitialInstallX86CopyEntry
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)


structure Trace where
  pre : List Event
  nested : Quic.InitialDerive.X86_64.Trace
  rx : List Event
  receive : List Quic.Copy.X86_64.Event
  tx : List Event
  transmit : List Quic.Copy.X86_64.Event
  tail : List Event

def Route (os : OS) (base : Val) (s out : Cpu) (log : Trace) :=
  ∃ a b c d e f, Path base s log.pre a ∧ log.pre.length = 10 ∧
    (Quic.InitialDerive.X86_64.Entry os (childPC base) a ∧
     Quic.InitialDerive.X86_64.Grants os (childPC base) a) ∧
    Quic.InitialDerive.X86_64.RunTo os (childPC base) a b log.nested ∧
    Path base b log.rx c ∧ log.rx.length ≤ 18 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.receive c d ∧ log.receive.length ≤ 52 ∧
    Path base d log.tx e ∧ log.tx.length ≤ 18 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.transmit e f ∧ log.transmit.length ≤ 52 ∧
    Path base f log.tail out ∧ log.tail.length = 12

def Run (os : OS) (base : Val) (s : Cpu) (trace : Trace) :=
  ∃ out, Route os base s out trace ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
    nonvolatile out = nonvolatile s ∧ out.flags.df = false ∧
    Post (bottom s) 2144 (pointers base s) (count s) s.mem.read out.mem.read

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry os base s ∧ Grants os base s ∧ CopyCode base s →
    Entry os base t ∧ Grants os base t ∧ CopyCode base t → Public s t →
    ∃ trace, Run os base s trace ∧ Run os base t trace

end Quic.InitialInstall.X86_64
