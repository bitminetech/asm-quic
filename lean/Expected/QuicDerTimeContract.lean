import Expected.QuicDerTimeLinked
import Expected.QuicHeapFreeContract
import Reference.QuicDerTime

namespace Quic.DerTime.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

inductive Callee where
  | digits
  deriving DecidableEq

structure Buffers where
  entry : Address
  digitsEntry : Address
  sp : Address
  ret : Address
  base : Address
  extent : Nat
  tlv : Address
  output : Address
  start : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 160
  | .linuxRV => 176
  | _ => 120

def writable (p : Profile) := frame p + p.stack
def stackBudget (p : Profile) := writable p + p.stack

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.tlv,24⟩
def window : Region := ⟨b.base,b.extent⟩
def answer : Region := ⟨b.output,16⟩
def cursor := b.base + BitVec.ofNat 64 b.start
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,stackBudget p⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack
def child (_ : Callee) := b.digitsEntry
def resume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 176
  | .linuxRV => 154
  | _ => 144)
def code : Region := ⟨b.entry,(fetchImage p).length⟩
def parser : Region := ⟨b.digitsEntry,DerDigits.imageExtent p⟩
def inputs := [b.input,b.window]
def images := [b.code p,b.parser p]
def writes := [b.answer,b.stack p]
def stage := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 96
  | .linuxRV => 112
  | _ => 0)

def field (i : Nat) := b.stage p + BitVec.ofNat 64 (16+i*8)
end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  tlvAlign : b.tlv.toNat % 8 = 0
  outputAlign : b.output.toNat % 8 = 0
  baseAlign : b.base.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.writes p ++ b.images p ++ b.inputs, r.Valid
  apart : (b.writes p ++ b.images p).Pairwise Region.Disjoint
  separate : ∀ w ∈ b.writes p, ∀ r ∈ b.inputs, w.Disjoint r
  returns : ∀ r ∈ b.writes p ++ b.images p, ¬ r.Contains b.ret

structure Source (b : Buffers) (mem : Bytes) (x : Input) : Prop where
  fits : b.start + x.content.length ≤ b.extent
  stopFits : b.start + x.content.length < 2^64
  tag : readLE mem b.tlv.toNat 8 = x.tag.toNat
  first : readLE mem (b.tlv.toNat+8) 8 = b.start
  last : readLE mem (b.tlv.toNat+16) 8 = b.start + x.content.length
  bytes : ∀ i (h : i < x.content.length),
    mem (b.base.toNat + b.start + i) = x.content[i]

structure Resolved {p : Profile} (l d : Load p) (b : Buffers) : Prop where
  entry : l.linkedEntry = (linkMap p).entry
  call : ∃ edge ∈ (linkMap p).incoming, l.linkedCall = edge.site
  current : b.entry = l.actualEntry
  returnPC : b.ret = continuation l
  digits : d.linkedEntry = DerDigits.linkedEntry p
  digitsCall : d.linkedCall = (linkMap p).digits.site
  common : d.slide = l.slide
  child : b.digitsEntry = d.actualEntry

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.window a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.answer a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.answer.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.DerTime.Registered
