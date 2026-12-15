import Expected.QuicLookupImages
import Expected.QuicSlotBaseline

namespace Quic.Lookup
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Inputs Pointers)
open Quic.StreamLost.Linked (Incoming)

/-- Addresses are public. The stack starts at the low address of the
    nested call and includes the outer return slot on x86. -/
structure Buffers where
  entry : Address
  target : Address
  ret : Address
  state : Address
  handle : Address
  output : Address
  low : Address
  size : Nat
  deriving DecidableEq

def atByte (a : Address) (n : Nat) := a + BitVec.ofNat 64 n
def frameLen (p : Profile) := (Slot.Registered.Frame.forProfile p).size
def owned (p : Profile) := p.stack + frameLen p

namespace Buffers
variable (b : Buffers) (p : Profile) (k : TableKind)
def ram : Region := ⟨b.state,b.size⟩
def input : Region := ⟨b.handle,8⟩
def result : Region := ⟨b.output,8⟩
def frame : Region := ⟨b.low,owned p⟩
def stack : Region := ⟨b.low,owned p + p.stack⟩
def sp := atByte b.low (owned p)
def fp := atByte b.low p.stack
def table := atByte b.state k.tableField
def count := atByte b.state k.countField
def stride := atByte (b.fp p) (Slot.Registered.Frame.forProfile p).stride
def ptrs : Pointers := ⟨b.state,b.table k,b.count k,b.stride p,b.handle,b.output,b.low⟩
def code : Region := ⟨b.entry,(Linked.text p k).length⟩
def callee : Region := ⟨b.target,(Slot.Registered.image p).length⟩
def incoming (e : Incoming) : Region :=
  ⟨b.ret - BitVec.ofNat 64 p.callLength - BitVec.ofNat 64 e.prefixBytes.length,e.window.length⟩
def branch := atByte b.entry (Linked.branch p k).off
def resume := atByte (b.branch p k) p.callLength
end Buffers

structure Loan where
  readable : Address → Prop
  exclusive : Address → Prop
  ordinary : Address → Prop
  executable : Address → Prop
  concurrent : List (Region × Bool)

structure Valid (p : Profile) (k : TableKind) (b : Buffers) (e : Incoming) (w : Loan) : Prop where
  aligned : b.handle.toNat % 8 = 0 ∧ b.output.toNat % 8 = 0 ∧ b.low.toNat % 16 = p.stack
  handle : b.input.Valid
  output : b.result.Valid
  stack : (b.stack p).Valid
  sp : b.low.toNat + owned p < 2^64
  stateInput : b.ram.Disjoint b.input
  stackData : (b.stack p).Disjoint b.ram ∧ (b.stack p).Disjoint b.input
  writeSep : b.result.Disjoint b.ram ∧ b.result.Disjoint b.input ∧ b.result.Disjoint (b.stack p)
  code : ∀ r ∈ [b.incoming p e,b.code p k,b.callee p],
    r.Valid ∧ b.ram.Disjoint r ∧ b.input.Disjoint r ∧ b.result.Disjoint r ∧
    (b.stack p).Disjoint r ∧ ∀ x, r.Contains x → w.executable x
  distinct : (b.code p k).Disjoint (b.callee p)
  ret : ¬ (b.code p k).Contains b.ret ∧ ¬ (b.callee p).Contains b.ret
  reads : ∀ r ∈ [b.ram,b.input,b.stack p], ∀ x, r.Contains x → w.readable x ∧ w.ordinary x
  writes : ∀ r ∈ [b.result,b.frame p], ∀ x, r.Contains x → w.exclusive x ∧ w.ordinary x
  interference : ∀ pair ∈ w.concurrent, pair.1.Disjoint b.result ∧ pair.1.Disjoint (b.stack p) ∧
    (pair.2 = true → pair.1.Disjoint b.ram ∧ pair.1.Disjoint b.input ∧
      pair.1.Disjoint (b.code p k) ∧ pair.1.Disjoint (b.callee p) ∧ pair.1.Disjoint (b.incoming p e))

def Holds (m : Address → BitVec 8) (base : Address) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), m (atByte base i) = bs[i].toBitVec

structure Data (p : Profile) (k : TableKind) where
  b : Buffers
  e : Incoming
  w : Loan
  l : Load p
  ch : Load p
  valid : Valid p k b e w
  v : Inputs
  layout : Slot.Layout k b.state v.table v.count v.stride b.size
  pc : l.actualEntry = b.entry
  resume : b.ret = atByte l.actualCall p.callLength
  origin : l.linkedEntry = Linked.entry p k
  incoming : e ∈ Linked.sites p k
  call : l.linkedCall = BitVec.ofNat 64 e.pc
  slide : ch.slide = l.slide
  callee : ch.linkedEntry = Slot.Registered.linkedEntry p
  nested : ch.linkedCall = Linked.childPC p k
  target : ch.actualEntry = b.target

structure Loaded {p : Profile} {k : TableKind} (d : Data p k) (m : Address → BitVec 8) : Prop where
  setup : Holds m (d.b.incoming p d.e).base d.e.window
  caller : Holds m d.b.entry (Linked.text p k)
  child : Holds m d.b.target (Slot.Registered.image p)

end Quic.Lookup
