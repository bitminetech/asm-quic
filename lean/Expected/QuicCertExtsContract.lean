import Expected.QuicCertExtsLinked
import Expected.QuicHeapFreeContract
import Reference.QuicCertExts

namespace Quic.CertExts.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

inductive Callee where
  | der | policy
  deriving DecidableEq

structure Buffers where
  entry : Address
  derEntry : Address
  policyEntry : Address
  sp : Address
  ret : Address
  base : Address
  extent : Nat
  span : Address
  output : Address
  start : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 1360
  | .linuxRV => 1376
  | _ => 1352

def writable (p : Profile) := frame p + p.stack
def stackBudget (p : Profile) := writable p + p.stack

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.span,16⟩
def window : Region := ⟨b.base,b.extent⟩
def answer : Region := ⟨b.output,24⟩
def cursor := b.base + BitVec.ofNat 64 b.start
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,stackBudget p⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack
def child : Callee → Address
  | .der => b.derEntry
  | .policy => b.policyEntry

def resume (site : Site) := b.entry + BitVec.ofNat 64 ((match p with
  | .linuxArm | .macosArm | .windowsArm => match site with
    | .wrapper => 80 | .item => 152 | .oid => 212 | .field => 416 | .octets => 500
  | .linuxRV => match site with
    | .wrapper => 68 | .item => 118 | .oid => 162 | .field => 318 | .octets => 382
  | _ => match site with
    | .wrapper => 93 | .item => 188 | .oid => 268 | .field => 508 | .octets => 617) + p.callLength)
def policyResume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 692
  | .linuxRV => 540
  | _ => 821)
def code : Region := ⟨b.entry,(fetchImage p).length⟩
def parser : Region := ⟨b.derEntry,DerNext.prefixSize p + DerNext.imageExtent p⟩
def policy : Region := ⟨b.policyEntry,ExtUnderstood.imageExtent p⟩
def inputs := [b.input,b.window]
def images := [b.code p,b.parser p,b.policy p]
def writes := [b.answer,b.stack p]
def stage := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 0
  | .linuxRV => 112
  | _ => 32)
def slot (i : Nat) := b.stage p + BitVec.ofNat 64 i
end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  spanAlign : b.span.toNat % 8 = 0
  outputAlign : b.output.toNat % 8 = 0
  baseAlign : b.base.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.writes p ++ b.images p ++ b.inputs, r.Valid
  apart : (b.writes p ++ b.images p).Pairwise Region.Disjoint
  separate : ∀ w ∈ b.writes p, ∀ r ∈ b.inputs, w.Disjoint r
  returns : ∀ r ∈ b.writes p ++ b.images p, ¬ r.Contains b.ret

abbrev Input := ByteArray

structure Source (b : Buffers) (mem : Bytes) (x : Input) : Prop where
  fits : b.start + x.size ≤ b.extent
  skip : b.start ≤ 7
  limit : x.size ≤ 2048
  stopFits : b.base.toNat + b.start + x.size < 2^64
  count : readLE mem b.span.toNat 8 = x.size
  first : readLE mem (b.span.toNat+8) 8 = b.start
  bytes : ∀ i (h : i < x.size), mem (b.base.toNat + b.start + i) = x[i]

structure Calls (p : Profile) where
  der : Site → Load p
  policy : Load p

structure Resolved {p : Profile} (l : Load p) (d : Calls p) (b : Buffers) : Prop where
  entry : l.linkedEntry = (linkMap p).entry
  call : ∃ edge ∈ (linkMap p).incoming, l.linkedCall = edge.site
  current : b.entry = l.actualEntry
  returnPC : b.ret = continuation l
  parser : ∀ j, (d.der j).linkedEntry = DerNext.linkedEntry p
  derCall : ∀ j, (d.der j).linkedCall = ((linkMap p).der j).site
  common : ∀ j, (d.der j).slide = l.slide
  child : ∀ j, b.derEntry = (d.der j).actualEntry
  policy : d.policy.linkedEntry = ExtUnderstood.linkedEntry p
  policyCall : d.policy.linkedCall = (linkMap p).policy.site
  policySlide : d.policy.slide = l.slide
  policyEntry : b.policyEntry = d.policy.actualEntry

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.window a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.answer a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.answer.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.CertExts.Registered
