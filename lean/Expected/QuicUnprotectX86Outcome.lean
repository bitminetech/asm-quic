import Expected.QuicUnprotectX86MaskCode
import Expected.QuicUnprotectX86Return
namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Crypto.Baseline (Authority)
open Quic.HeapFree.Registered (Event)


structure TailTrace where
  prepare : List Event
  header : List Quic.MaskHeader.X86_64.Event
  commit : List Event

inductive Trace where
  | short (path : List Event)
  | full (prefixPath : PrefixTrace) (suffix : TailTrace)

def steps : Trace → Nat
  | .short log => log.length
  | .full pre tail =>
    pre.start.guard.length + pre.start.copy.before.length +
    (pre.start.copy.nested.map List.length).getD 0 + pre.start.copy.afterCopy.length +
    pre.start.launch.length + pre.hp.pre.length + pre.hp.aes.length + pre.hp.tail.length +
    tail.prepare.length + tail.header.length + tail.commit.length

def MaskRun (base : Val) (s a b : Cpu) (events : List Quic.MaskHeader.X86_64.Event) :=
  Quic.MaskHeader.X86_64.Entry (maskPC base) a (maskRead s) (maskWrite s) (maskExec base) ∧
  events = Quic.MaskHeader.X86_64.fixedTrace (maskPC base) a ∧
  Quic.MaskHeader.X86_64.Fetched (maskPC base) a events b

def TailPath (os : OS) (base : Val) (s t : Cpu) (log : TailTrace) :=
  ∃ a b out, Path base t log.prepare a ∧ log.prepare.length = 20 ∧
    MaskRun base s a b log.header ∧
    Path base b log.commit out ∧ log.commit.length = 15 ∧ Returned s out 0

def Run (os : OS) (base : Val) (s : Cpu) (l : Authority) : Trace → Prop
  | .short log => ¬(pointers s).fits ∧ log.length ≤ 26 ∧
      ∃ out, Path base s log out ∧ Returned s out 3
  | .full pre tail => (pointers s).fits ∧
      ∃ t, PrefixPath os base s t l pre ∧ TailPath os base s t tail

def Allowed (os : OS) (base : Val) (s : Cpu) (l : Authority) :=
  Entry os base s ∧ Grants os base s l ∧
    CopyCode base s ∧ MaskCode base s

def EqualAt (os : OS) (base : Val) :=
  ∀ s t l k, Allowed os base s l → Allowed os base t k → Public s t →
    ∃ trace, Run os base s l trace ∧ Run os base t k trace

end Quic.Unprotect.X86_64
