import Expected.QuicUnprotectARM64MaskCode
import Expected.QuicUnprotectARM64Return
namespace Quic.Unprotect.ARM64
open Arm64 Quic.Baseline
open Crypto.Baseline (BorrowScope)
open Quic.HeapFree.Registered (Event)


structure TailTrace where
  prepare : List Event
  header : List Quic.MaskHeader.ARM64.Event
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

def MaskRun (base : Address) (_s a b : State) (events : List Quic.MaskHeader.ARM64.Event) :=
  Quic.MaskHeader.ARM64.Entry (maskPC base) a ∧
  events = Quic.MaskHeader.ARM64.fixedTrace (maskPC base) a ∧
  Quic.MaskHeader.ARM64.Fetched (Quic.MaskHeader.ARM64.program (maskPC base)) a events b

def TailPath (os : OS) (base : Address) (s t : State) (log : TailTrace) :=
  ∃ a b out, Path (win os) base t log.prepare a ∧ log.prepare.length = 22 ∧
    MaskRun base s a b log.header ∧
    Path (win os) base b log.commit out ∧ log.commit.length = 20 ∧ Returned s out 0

def Run (os : OS) (base : Address) (s : State) (l : BorrowScope) : Trace → Prop
  | .short log => ¬(pointers s).fits ∧ log.length ≤ 24 ∧
      ∃ out, Path (win os) base s log out ∧ Returned s out 3
  | .full pre tail => (pointers s).fits ∧
      ∃ t, PrefixPath os base s t l pre ∧ TailPath os base s t tail

def Allowed (os : OS) (base : Address) (s : State) (l : BorrowScope) :=
  Entry os base s ∧ Grants os base s l ∧
    CopyCode base s ∧ MaskCode base s

def EqualAt (os : OS) (base : Address) :=
  ∀ s t l k, Allowed os base s l → Allowed os base t k → Public s t →
    ∃ trace, Run os base s l trace ∧ Run os base t k trace

end Quic.Unprotect.ARM64
