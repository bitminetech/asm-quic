import Expected.QuicUnprotectRISCV64MaskCode
import Expected.QuicUnprotectRISCV64Return
noncomputable section
namespace Quic.Unprotect.RISCV64
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)


structure TailTrace where
  prepare : List Event
  header : List Quic.MaskHeader.RISCV64.Event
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

def MaskRun (p : Placement) (base : Address) (s a b : RAMMachine) (events : List Quic.MaskHeader.RISCV64.Event) :=
  ∃ upper status mode, let c := maskContext p base s a upper status mode
    Quic.MaskHeader.RISCV64.Entry c ∧ events = Quic.MaskHeader.RISCV64.fixedTrace c ∧
    (Quic.MaskHeader.RISCV64.run Quic.MaskHeader.RISCV64.sites.length).run a = .ok (some events) b

def TailPath (p : Placement) (base : Address) (s t : RAMMachine) (log : TailTrace) :=
  ∃ a b out, Path base t log.prepare a ∧ log.prepare.length = 29 ∧
    MaskRun p base s a b log.header ∧
    Path base b log.commit out ∧ log.commit.length = 30 ∧ Returned p s out 0

def Run (p : Placement) (base : Address) (s : RAMMachine) (l : Native.Rights) : Trace → Prop
  | .short log => ¬(pointers s).fits ∧ log.length ≤ 39 ∧
      ∃ out, Path base s log out ∧ Returned p s out 3
  | .full pre tail => (pointers s).fits ∧
      ∃ t, PrefixPath p base s t l pre ∧ TailPath p base s t tail

def Allowed (p : Placement) (base : Address) (s : RAMMachine) (l : Native.Rights) :=
  Entry p base s l ∧ Grants p base s l ∧
    CopyResources p base s ∧ MaskCode p base s

def EqualAt (p : Placement) (base : Address) :=
  ∀ s t l k, Allowed p base s l → Allowed p base t k → Public s t →
    ∃ trace, Run p base s l trace ∧ Run p base t k trace

end Quic.Unprotect.RISCV64
