import Expected.QuicPut24Contract
import Requirements.QuicAlpnLibp2p

namespace Quic.AlpnLibp2p

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

inductive Caller where
  | encryptedExtensions | clientHello
  deriving DecidableEq

def linkedEntry : Profile → Address
  | .linuxArm => 0x24f210
  | .linuxRV => 0x521a0
  | .linuxX86 => 0x240b20
  | .macosArm => 0x100010130
  | .macosX86 => 0x1000109a0
  | .windowsArm => 0x140019710
  | .windowsX86 => 0x14001b1f0

def linkedCall : Profile → Caller → Address
  | .linuxArm, .encryptedExtensions => 0x24f188
  | .linuxArm, .clientHello => 0x25043c
  | .linuxRV, .encryptedExtensions => 0x52126
  | .linuxRV, .clientHello => 0x52ef8
  | .linuxX86, .encryptedExtensions => 0x240a94
  | .linuxX86, .clientHello => 0x241f80
  | .macosArm, .encryptedExtensions => 0x1000100a8
  | .macosArm, .clientHello => 0x10001135c
  | .macosX86, .encryptedExtensions => 0x100010914
  | .macosX86, .clientHello => 0x100011e00
  | .windowsArm, .encryptedExtensions => 0x140019688
  | .windowsArm, .clientHello => 0x14001a93c
  | .windowsX86, .encryptedExtensions => 0x14001b164
  | .windowsX86, .clientHello => 0x14001c650

def imageExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 144
  | .linuxRV => 152
  | _ => 200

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

end Quic.AlpnLibp2p
