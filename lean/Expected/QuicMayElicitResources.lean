import Expected.QuicMayElicitLinked

namespace Quic.MayElicit.Resources

open Quic.Baseline Quic.Put24.Contract

inductive Area where
  | gate | ring | stack | conn | packet | space | needs | output
  deriving DecidableEq

/-- The stack base is the low end, 64 bytes below the incoming SP.
The incoming x86 return word is above those private bytes. -/
structure Key where
  base : Area → Address
  continuation : Address

def size (p : Profile) : Area → Nat
  | .gate => if p.stack = 8 then 162 else if p = .linuxRV then 136 else 152
  | .ring => Quic.RingFree.Registered.textSize p
  | .stack => 64 + p.stack
  | .conn => 2240
  | .packet => 16
  | .space | .needs | .output => 8

def region (p : Profile) (k : Key) (a : Area) : Region := ⟨k.base a, size p a⟩

def mutableArea (a : Area) : Bool := a == .stack || a == .output

def permission (a : Area) (mode : Access) : Bool :=
  match mode with
  | .fetch => a == .gate || a == .ring
  | .read => a != .gate && a != .ring && a != .output
  | .write => mutableArea a

/-- Established by the caller and loader for the whole synchronous call.
Read-only borrows may overlap. In particular the space flags can be within
the connection. The scheduler excludes aliases of the private stack and output. -/
structure Lease (p : Profile) (k : Key) (grant : Access → Address → Prop) : Prop where
  valid : ∀ a, (region p k a).Valid
  aligned : ∀ a, a ≠ .gate → a ≠ .ring → (k.base a).toNat % 8 = 0
  separate : ∀ a b, a ≠ b → AllowsConcurrent (region p k a) (region p k b)
    (mutableArea a) (mutableArea b)
  authorized : ∀ a mode, permission a mode → ∀ i, i < size p a →
    (mode = .write → a = .stack → i < 64) → grant mode (k.base a + BitVec.ofNat 64 i)

structure Span where
  area : Area
  mode : Access
  off : Nat
  width : Nat
  deriving DecidableEq

def Span.event (k : Key) (s : Span) : Event :=
  ⟨s.mode, k.base s.area + BitVec.ofNat 64 s.off, s.width⟩

def Span.ok (p : Profile) (s : Span) : Bool :=
  permission s.area s.mode && decide (0 < s.width) &&
    decide (s.off + s.width ≤ size p s.area) &&
    (s.mode != .write || s.area != .stack || decide (s.off + s.width ≤ 64))

private def rd (a : Area) (off : Nat) : Span := ⟨a, .read, off, 8⟩
private def wr (a : Area) (off : Nat) : Span := ⟨a, .write, off, 8⟩

/-- One row per retired instruction. Paired operations have two data events.
RV64 fetch widths include the extra halfword fetched at aligned compressed
instructions, including the halfword following the nested return. -/
structure Row where
  pc : Nat
  width : Nat
  data : List Span

def Row.spans (p : Profile) (area : Area) (row : Row) : List Span :=
  if p = .linuxRV ∧ row.pc % 4 = 2 ∧ row.width = 4 then
    ⟨area, .fetch, row.pc, 2⟩ :: ⟨area, .fetch, row.pc + 2, 2⟩ :: row.data
  else ⟨area, .fetch, row.pc, row.width⟩ :: row.data

def x86Prefix : List Row :=
  [⟨0, 4, []⟩,
   ⟨4, 4, [wr .stack 8]⟩,
   ⟨8, 5, [wr .stack 16]⟩,
   ⟨13, 5, [wr .stack 24]⟩,
   ⟨18, 5, [wr .stack 32]⟩,
   ⟨23, 5, [wr .stack 40]⟩,
   ⟨28, 5, []⟩,
   ⟨33, 5, [wr .stack 0]⟩]

def x86Suffix : List Row :=
  [⟨38, 4, [rd .stack 8]⟩,
   ⟨42, 5, [rd .stack 16]⟩,
   ⟨47, 5, [rd .stack 24]⟩,
   ⟨52, 5, [rd .stack 32]⟩,
   ⟨57, 5, [rd .stack 40]⟩,
   ⟨62, 5, [rd .packet 8]⟩,
   ⟨67, 3, []⟩,
   ⟨70, 4, [rd .needs 0]⟩,
   ⟨74, 4, []⟩,
   ⟨78, 3, []⟩,
   ⟨81, 7, [rd .packet 0]⟩,
   ⟨88, 4, []⟩,
   ⟨92, 7, [rd .space 0]⟩,
   ⟨99, 4, []⟩,
   ⟨103, 3, []⟩,
   ⟨106, 7, [rd .conn 2224]⟩,
   ⟨113, 7, []⟩,
   ⟨120, 4, []⟩,
   ⟨124, 7, [rd .conn 2232]⟩,
   ⟨131, 4, []⟩,
   ⟨135, 3, []⟩,
   ⟨138, 3, []⟩,
   ⟨141, 3, []⟩,
   ⟨144, 3, []⟩,
   ⟨147, 5, [rd .stack 48]⟩,
   ⟨152, 3, [wr .output 0]⟩,
   ⟨155, 2, []⟩,
   ⟨157, 4, []⟩,
   ⟨161, 1, [rd .stack 64]⟩]

def armPrefix : List Row :=
  [⟨0, 4, [wr .stack 0, wr .stack 8]⟩,
   ⟨4, 4, []⟩,
   ⟨8, 4, [wr .stack 16, wr .stack 24]⟩,
   ⟨12, 4, [wr .stack 32, wr .stack 40]⟩,
   ⟨16, 4, [wr .stack 48]⟩,
   ⟨20, 4, []⟩,
   ⟨24, 4, []⟩]

def armSuffix : List Row :=
  [⟨28, 4, [rd .stack 16, rd .stack 24]⟩,
   ⟨32, 4, [rd .stack 32, rd .stack 40]⟩,
   ⟨36, 4, [rd .stack 48]⟩,
   ⟨40, 4, [rd .packet 0, rd .packet 8]⟩,
   ⟨44, 4, [rd .space 0]⟩,
   ⟨48, 4, [rd .needs 0]⟩,
   ⟨52, 4, []⟩,
   ⟨56, 4, []⟩,
   ⟨60, 4, []⟩,
   ⟨64, 4, []⟩,
   ⟨68, 4, []⟩,
   ⟨72, 4, []⟩,
   ⟨76, 4, []⟩,
   ⟨80, 4, []⟩,
   ⟨84, 4, []⟩,
   ⟨88, 4, []⟩,
   ⟨92, 4, [rd .conn 2224]⟩,
   ⟨96, 4, [rd .conn 2232]⟩,
   ⟨100, 4, []⟩,
   ⟨104, 4, []⟩,
   ⟨108, 4, []⟩,
   ⟨112, 4, []⟩,
   ⟨116, 4, []⟩,
   ⟨120, 4, []⟩,
   ⟨124, 4, []⟩,
   ⟨128, 4, [rd .stack 56]⟩,
   ⟨132, 4, []⟩,
   ⟨136, 4, [wr .output 0]⟩,
   ⟨140, 4, []⟩,
   ⟨144, 4, [rd .stack 0, rd .stack 8]⟩,
   ⟨148, 4, []⟩]

def rvPrefix : List Row :=
  [⟨0, 4, []⟩,
   ⟨2, 2, [wr .stack 48]⟩,
   ⟨4, 4, [wr .stack 0]⟩,
   ⟨6, 2, [wr .stack 8]⟩,
   ⟨8, 4, [wr .stack 16]⟩,
   ⟨10, 2, [wr .stack 24]⟩,
   ⟨12, 4, [wr .stack 32]⟩,
   ⟨14, 2, []⟩,
   ⟨16, 4, []⟩]

def rvSuffix : List Row :=
  [⟨20, 4, [rd .stack 0]⟩,
   ⟨22, 2, [rd .stack 8]⟩,
   ⟨24, 4, [rd .stack 16]⟩,
   ⟨26, 2, [rd .stack 24]⟩,
   ⟨28, 4, [rd .stack 32]⟩,
   ⟨30, 4, [rd .packet 8]⟩,
   ⟨34, 4, []⟩,
   ⟨38, 4, [rd .needs 0]⟩,
   ⟨42, 4, []⟩,
   ⟨46, 4, []⟩,
   ⟨50, 4, [rd .packet 0]⟩,
   ⟨54, 4, []⟩,
   ⟨58, 4, [rd .space 0]⟩,
   ⟨62, 4, []⟩,
   ⟨66, 4, []⟩,
   ⟨70, 4, []⟩,
   ⟨74, 4, []⟩,
   ⟨78, 4, [rd .conn 2224]⟩,
   ⟨82, 4, []⟩,
   ⟨86, 4, [rd .conn 2232]⟩,
   ⟨90, 4, []⟩,
   ⟨94, 4, []⟩,
   ⟨98, 4, []⟩,
   ⟨102, 4, []⟩,
   ⟨106, 4, []⟩,
   ⟨110, 4, []⟩,
   ⟨114, 4, []⟩,
   ⟨118, 2, [rd .stack 40]⟩,
   ⟨120, 4, []⟩,
   ⟨124, 4, [wr .output 0]⟩,
   ⟨128, 4, []⟩,
   ⟨130, 2, [rd .stack 48]⟩,
   ⟨132, 4, []⟩,
   ⟨134, 2, []⟩]

def prefixRows (p : Profile) :=
  if p.stack = 8 then x86Prefix else if p = .linuxRV then rvPrefix else armPrefix

def suffixRows (p : Profile) :=
  if p.stack = 8 then x86Suffix else if p = .linuxRV then rvSuffix else armSuffix

def ringRows (p : Profile) : List Row :=
  (Quic.RingFree.Registered.fetchSites p).map fun (off, width) =>
    let data :=
      if off = (if p = .linuxRV then 4 else 0) then [rd .conn 2216]
      else if off = (if p.stack = 8 then 7 else if p = .linuxRV then 8 else 4) then
        [rd .conn 2200]
      else if off = (if p.stack = 8 then 20 else 16) then
        [wr .stack (if p.stack = 8 then 48 else if p = .linuxRV then 40 else 56)]
      else if p.stack = 8 ∧ off = 25 then [rd .stack 0]
      else []
    ⟨off, width, data⟩

def schedule (p : Profile) : List Span :=
  (prefixRows p).flatMap (Row.spans p .gate) ++
  (ringRows p).flatMap (Row.spans p .ring) ++
  (suffixRows p).flatMap (Row.spans p .gate)

def steps (p : Profile) : Nat :=
  if p.stack = 8 then 44 else if p = .linuxRV then 50 else 45

def events (p : Profile) (k : Key) := (schedule p).map (Span.event k)

def duration (t : Timing) (env : t.Environment) (p : Profile) (k : Key) : Nat :=
  steps p * t.retireCost env + ((events p k).map (t.cost env)).sum

def Bounds (p : Profile) (k : Key) (grant : Access → Address → Prop) : Prop :=
  ∀ s ∈ schedule p, Fits (region p k s.area) (s.event k) ∧
    (∀ i, i < s.width → grant s.mode ((s.event k).address + BitVec.ofNat 64 i)) ∧
    (s.mode = .write → s.area = .output ∨ (s.area = .stack ∧ s.off + s.width ≤ 64))

def Expected : Prop :=
  ∀ p, (prefixRows p).length + (ringRows p).length + (suffixRows p).length = steps p ∧
    (ringRows p).length = 7 ∧
    ((schedule p).filter fun s => s.area == .output) = [wr .output 0] ∧
    (∀ k grant, Lease p k grant → Bounds p k grant) ∧
    (∀ t env k k', k = k' → events p k = events p k' ∧ duration t env p k = duration t env p k')

end Quic.MayElicit.Resources
