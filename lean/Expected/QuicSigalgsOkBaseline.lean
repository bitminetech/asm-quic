import Expected.QuicPut24Contract
import Requirements.QuicSigalgsOk

namespace Quic.SigalgsOk

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

inductive Caller where
  | certificateRequest | clientHello
  deriving DecidableEq

def linkedEntry : Profile → Address
  | .linuxX86 => 0x240b80
  | .windowsX86 => 0x14001b250
  | .macosX86 => 0x100010a00
  | .linuxArm => 0x24f2b0
  | .windowsArm => 0x1400197b0
  | .macosArm => 0x1000101d0
  | .linuxRV => 0x52220

def linkedCall : Profile → Caller → Address
  | .linuxX86, .certificateRequest => 0x240df3
  | .linuxX86, .clientHello => 0x24205e
  | .windowsX86, .certificateRequest => 0x14001b4c3
  | .windowsX86, .clientHello => 0x14001c72e
  | .macosX86, .certificateRequest => 0x100010c73
  | .macosX86, .clientHello => 0x100011ede
  | .linuxArm, .certificateRequest => 0x24f510
  | .linuxArm, .clientHello => 0x250520
  | .windowsArm, .certificateRequest => 0x140019a10
  | .windowsArm, .clientHello => 0x14001aa20
  | .macosArm, .certificateRequest => 0x100010430
  | .macosArm, .clientHello => 0x100011440
  | .linuxRV, .certificateRequest => 0x523b4
  | .linuxRV, .clientHello => 0x52fa6

def incoming : Profile → Caller → List UInt8 × List UInt8
  | .linuxX86, .certificateRequest | .macosX86, .certificateRequest | .windowsX86, .certificateRequest =>
    ([0xe8, 0x88, 0xfd, 0xff, 0xff], [0x48, 0x8b, 0x44, 0x24, 0x28])
  | .linuxX86, .clientHello | .macosX86, .clientHello | .windowsX86, .clientHello =>
    ([0xe8, 0x1d, 0xeb, 0xff, 0xff], [0x48, 0x8b, 0x44, 0x24, 0x28])
  | .linuxArm, .certificateRequest | .macosArm, .certificateRequest | .windowsArm, .certificateRequest =>
    ([0x68, 0xff, 0xff, 0x97], [0xe0, 0x07, 0x40, 0xf9])
  | .linuxArm, .clientHello | .macosArm, .clientHello | .windowsArm, .clientHello =>
    ([0x64, 0xfb, 0xff, 0x97], [0xe0, 0x07, 0x40, 0xf9])
  | .linuxRV, .certificateRequest =>
    ([0xef, 0xf0, 0xdf, 0xe6], [0x66, 0x75])
  | .linuxRV, .clientHello =>
    ([0xef, 0xf0, 0xaf, 0xa7], [0x66, 0x75])

def LoadedCaller {p : Profile} (l : Load p) (read : Address → BitVec 8) : Prop :=
  ∃ c, l.linkedCall = linkedCall p c ∧
    let bytes := (incoming p c).1 ++ (incoming p c).2
    (Region.mk l.actualCall bytes.length).Valid ∧
      ∀ i (h : i < bytes.length), read (l.actualCall + BitVec.ofNat 64 i) = bytes[i].toBitVec

def imageExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 90
  | .linuxRV => 82
  | _ => 116

def callReturn {p : Profile} (l : Load p) : Address :=
  l.actualCall + BitVec.ofNat 64 p.callLength

def address (p : Address) (off : Nat) : Address := p + BitVec.ofNat 64 off

def region (base : Address) (size : Nat) : Region := ⟨base, size⟩

def slice (read : Address → BitVec 8) (p : Address) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (read p).toNat :: slice read (p + 1) n

/-- Only the received extension bytes and call geometry are public. -/
structure Public where
  entry : Address
  span : Address
  countPointer : Address
  output : Address
  stack : Address
  returnPC : Address
  extent : Nat
  bytes : List UInt8
  deriving DecidableEq

structure EntryGeometry (profile : Profile) (p : Public) : Prop where
  spanValid : (region p.span p.extent).Valid
  countValid : (region p.countPointer 8).Valid
  outputValid : (region p.output 8).Valid
  stackValid : (region p.stack profile.stack).Valid
  codeValid : (region p.entry (imageExtent profile)).Valid
  spanAligned : p.span.toNat % 8 = 0
  countAligned : p.countPointer.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  separatedSpan : (region p.output 8).Disjoint (region p.span p.extent)
  separatedCount : (region p.output 8).Disjoint (region p.countPointer 8)
  separatedStack : (region p.output 8).Disjoint (region p.stack profile.stack)
  separatedImage : (region p.output 8).Disjoint (region p.entry (imageExtent profile))
  separatedReturn : (region p.output 8).Disjoint
    (region p.returnPC (if profile.stack = 8 then 1 else 4))

structure Access where
  pc : Address
  fetch : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def Inside (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

def AllowsRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) =>
    Inside (region p.countPointer 8) a w ∨ Inside (region p.span p.extent) a w ∨
    Inside (region p.stack profile.stack) a w

def AllowsWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside (region p.output 8) a w

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  entry : Load profile → State → Prop
  key : Load profile → State → Public
  run : Load profile → State → List Access → State → Prop
  trace : Public → List Access
  before : State → Address → BitVec 8
  word : State → Address → BitVec 64
  status : State → BitVec 64
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  bound : Nat → Nat
  ordinary : Address → List Address

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → List Access → m.State → Prop) : Prop :=
  ∀ load s events t, m.entry load s → m.run load s events t → P load s events t

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s _ t =>
    let p := m.key l s
    m.word t p.output = (reference p.bytes).2 ∧
    (∀ a, ¬ (region p.output 8).Contains a → m.before t a = m.before s a) ∧
    m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s events t l' s' events' t', m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s events t → m.run l' s' events' t' →
    m.word t (m.key l s).output = m.word t' (m.key l' s').output

def TraceFootprint {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s events _ => ∀ e ∈ events,
    let p := m.key l s
    0 < e.fetch ∧ Inside (region p.entry (imageExtent profile)) e.pc e.fetch ∧
    AllowsRead profile p e.read ∧ AllowsWrite p e.write

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ load s, m.entry load s → ∃ t, m.run load s (m.trace (m.key load s)) t) ∧
  Results m fun l s events _ => events.length ≤ m.bound (m.key l s).extent

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s events _ => events = m.trace (m.key l s)

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l s events t l' s' events' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s events t → m.run l' s' events' t' →
    (events.map charge).sum = (events'.map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s events _ =>
    (events.filterMap fun e => if e.pc ∈ m.ordinary (m.key l s).entry then none else some ExternalAction.os) = []

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Results m fun l s _ t => m.status t = (reference (m.key l s).bytes).1
    capacity := Results m fun _ _ _ t => m.status t ≠ 1
    output := Output m
    independence := Independent m
    rollback := Results m fun _ s _ t => m.status t ≠ 0 → m.before t = m.before s
    commits := Results m fun _ _ _ t => m.status t = 0
    footprint := TraceFootprint m
    abi := Results m fun l s _ t => m.abi l s t
    execution := Bounded m
    trace := PublicTrace m
    disclosure := Output m
    timing := PublicTiming m
    interaction := Interaction m }

end Quic.SigalgsOk
