import Expected.QuicHeapAllocContract
import Expected.QuicConnDeadlineImages
import Expected.QuicLookupBaseline
import Reference.QuicConnDeadline

namespace Quic.ConnDeadline
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Lookup (atByte Holds Loan)
open Quic.HeapAlloc.Registered (inside)
open Quic.WakeAt.Registered (fetchExtent)

def frameSize : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 64
  | _ => 48

def tempOffset : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 48
  | .linuxRV => 32
  | _ => 8

structure Args where
  entry : Address
  target : Address
  ret : Address
  base : Address
  conn : Address
  node : Address
  wake : Address
  prior : Address

def Args.candidate (a : Args) (p : Profile) (j : Fin 8) : Address :=
  match j.val with
  | 0 => a.node + 208
  | 1 => a.conn + 2304
  | 2 => a.conn + 2312
  | 3 => a.conn + 2336
  | 4 => a.conn + 2344
  | 5 => a.conn + 2008
  | 6 => a.conn + 1384
  | _ => atByte a.base (tempOffset p)

def Args.project (a : Args) (read : Address → Address) : Timers :=
  ⟨read (a.conn+8),read (a.conn+72),read (a.conn+2304),read (a.conn+2312),
   read (a.conn+2336),read (a.conn+2344),read (a.conn+2008),read (a.conn+1384),
   read (a.conn+2328),read (a.node+104),read (a.node+208)⟩

def Args.branch (a : Args) (p : Profile) (j : Fin 8) :=
  atByte a.entry (Linked.branch p j).off
def Args.resume (a : Args) (p : Profile) (j : Fin 8) :=
  atByte (a.branch p j) p.callLength

structure Data (p : Profile) extends Args where
  t : Timers
  w : Loan
  l : Load p
  ch : Fin 8 → Load p
  pc : l.actualEntry = entry
  origin : l.linkedEntry = Linked.entry p
  call : l.linkedCall = BitVec.ofNat 64 (Linked.source p).pc
  resumePC : ret = atByte l.actualCall p.callLength
  slide : ∀ j, (ch j).slide = l.slide
  callee : ∀ j, (ch j).linkedEntry = WakeAt.Registered.linkedEntry p
  nested : ∀ j, (ch j).linkedCall = Linked.childPC p j
  dest : ∀ j, (ch j).actualEntry = target

variable {p : Profile}
namespace Data
variable (d : Data p)
def code : Region := ⟨d.entry,(Linked.image p).length⟩
def child : Region := ⟨d.target,fetchExtent p⟩
def incoming : Region :=
  ⟨d.l.actualCall - BitVec.ofNat 64 (Linked.source p).prefixBytes.length,(Linked.source p).window.length⟩
def connection : Region := ⟨d.conn,2520⟩
def header : Region := ⟨d.node,216⟩
def output : Region := ⟨d.wake,8⟩
def frame : Region := ⟨d.base,frameSize p⟩
def stack : Region := ⟨d.base,frameSize p + p.stack⟩
def texts := [d.code,d.incoming,d.child]
def inputs := [d.connection,d.header,d.stack]
def readable (a : Address) (n : Nat) :=
  inside d.connection a n ∨ inside d.header a n ∨ inside d.stack a n
def writable (a : Address) := d.frame.Contains a ∨ d.output.Contains a
def result := (reference d.t d.prior).2
end Data

structure Loans (d : Data p) : Prop where
  conn : d.connection.Valid
  node : d.header.Valid
  wake : d.output.Valid
  stack : d.base.toNat + d.stack.size < 2^64
  alignment : d.conn.toNat % 8 = 0 ∧ d.node.toNat % 8 = 0 ∧ d.wake.toNat % 8 = 0
  base : d.base.toNat % 16 = p.stack
  inputs : d.stack.Disjoint d.connection ∧ d.stack.Disjoint d.header
  output : ∀ r ∈ d.inputs, d.output.Disjoint r
  text : ∀ r ∈ d.texts, r.Valid ∧ d.stack.Disjoint r ∧ d.output.Disjoint r ∧
    d.connection.Disjoint r ∧ d.header.Disjoint r ∧ ∀ a, r.Contains a → d.w.executable a
  distinct : d.code.Disjoint d.child
  ret : ¬ d.code.Contains d.ret ∧ ¬ d.child.Contains d.ret
  reads : ∀ r ∈ d.output :: d.inputs, ∀ a, r.Contains a → d.w.readable a ∧ d.w.ordinary a
  writes : ∀ a, d.writable a → d.w.exclusive a
  concurrent : ∀ pair ∈ d.w.concurrent, pair.1.Disjoint d.stack ∧ pair.1.Disjoint d.output ∧
    (pair.2 = true → pair.1.Disjoint d.connection ∧ pair.1.Disjoint d.header ∧
      ∀ r ∈ d.texts, pair.1.Disjoint r)

def childBytes : Profile → List UInt8
  | .linuxRV => WakeAt.Registered.rvFetchImage
  | p => WakeAt.Registered.image p

structure Loaded (d : Data p) (m : Address → BitVec 8) : Prop where
  setup : Holds m d.incoming.base (Linked.source p).window
  body : Holds m d.entry (Linked.image p)
  wake : Holds m d.target (childBytes p)

end Quic.ConnDeadline
