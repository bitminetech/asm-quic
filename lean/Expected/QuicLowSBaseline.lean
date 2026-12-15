import Expected.QuicPut24Contract
import Expected.QuicLowSReference

namespace Quic.LowS

open Quic.Baseline
open Quic.Put24.Contract (Load Profile LoadPreserved)

def address (p : Address) (offset : Nat) := p + BitVec.ofNat 64 offset

def region (p : Address) (size : Nat) : Region := ⟨p, size⟩

def imageExtent : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 198
  | .linuxArm | .macosArm | .windowsArm => 252
  | .linuxRV => 196

def linkedEntry : Profile → Address
  | .linuxX86 => 0x23ba80
  | .macosX86 => 0x10000b900
  | .windowsX86 => 0x140016150
  | .linuxArm => 0x24a4f0
  | .macosArm => 0x10000b410
  | .windowsArm => 0x1400149f0
  | .linuxRV => 0x4e010

def linkedCall : Profile → Address
  | .linuxX86 => 0x23caa9
  | .macosX86 => 0x10000c929
  | .windowsX86 => 0x140017179
  | .linuxArm => 0x24b480
  | .macosArm => 0x10000c3a0
  | .windowsArm => 0x140015980
  | .linuxRV => 0x4ed20

def callReturn {profile : Profile} (load : Load profile) : Address :=
  address load.actualCall profile.callLength

/-- The signature bytes, addresses, and load mapping are public. -/
structure Public where
  entry : Address
  buffer : Address
  stack : Address
  returnPC : Address
  bytes : Vector UInt8 32

def snapshot (read : Address → BitVec 8) (p : Address) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofBitVec (read (address p i.val))

def halfOffset : Nat := 8074

def orderOffset : Nat := 8106

def constantExtent : Profile → Nat
  | .linuxRV => 64
  | _ => 0

structure EntryGeometry (profile : Profile) (p : Public) : Prop where
  codeValid : (region p.entry (imageExtent profile)).Valid
  stateValid : (region p.buffer 32).Valid
  stateAligned : p.buffer.toNat % 8 = 0
  stackValid : (region p.stack profile.stack).Valid
  constantValid : (region (address p.entry halfOffset) (constantExtent profile)).Valid
  separateCode : (region p.buffer 32).Disjoint (region p.entry (imageExtent profile))
  separateConstants : (region p.buffer 32).Disjoint
    (region (address p.entry halfOffset) (constantExtent profile))
  separateStack : (region p.buffer 32).Disjoint (region p.stack profile.stack)
  separateReturn : (region p.buffer 32).Disjoint
    (region p.returnPC (if profile.stack = 8 then 1 else 4))
  returnOutside : ¬ (region p.entry (imageExtent profile)).Contains p.returnPC

structure Access where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def Inside (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

def AllowsRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside (region p.buffer 32) a w ∨
    Inside (region p.stack profile.stack) a w ∨
    Inside (region (address p.entry halfOffset) (constantExtent profile)) a w

def AllowsWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside (region p.buffer 32) a w

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  entry : Load profile → State → Prop
  key : Load profile → State → Public
  run : Load profile → State → List Access → State → Prop
  before : State → Address → BitVec 8
  status : State → BitVec 64
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  bound : Nat
  ordinary : Address → List Address

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → List Access → m.State → Prop) : Prop :=
  ∀ load s trace t, m.entry load s → m.run load s trace t → P load s trace t

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s _ t =>
    let p := m.key l s
    snapshot (m.before t) p.buffer = (reference p.bytes).2 ∧
    (∀ a, ¬ (region p.buffer 32).Contains a → m.before t a = m.before s a) ∧
    m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s trace t l' s' trace' t', m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s trace t → m.run l' s' trace' t' →
    snapshot (m.before t) (m.key l s).buffer = snapshot (m.before t') (m.key l' s').buffer

def TraceFootprint {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s trace _ => ∀ e ∈ trace,
    let p := m.key l s
    (region p.entry (imageExtent profile)).Contains e.pc ∧
    AllowsRead profile p e.read ∧ AllowsWrite p e.write

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ load s, m.entry load s → ∃ trace t, m.run load s trace t) ∧
  Results m fun _ _ trace _ => trace.length ≤ m.bound

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s trace t l' s' trace' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s trace t → m.run l' s' trace' t' →
    trace = trace'

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l s trace t l' s' trace' t',
    m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s trace t → m.run l' s' trace' t' →
    (trace.map charge).sum = (trace'.map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s trace _ => ∀ e ∈ trace, e.pc ∈ m.ordinary (m.key l s).entry

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Results m fun l s _ t => m.status t = (reference (m.key l s).bytes).1
    capacity := Results m fun _ _ _ t => m.status t ≠ 1
    output := Output m
    independence := Independent m
    rollback := Results m fun _ s _ t => m.status t ≠ 0 → m.before t = m.before s
    commits := Results m fun l s _ t => m.status t = 0 ↔
      (normalize (EthLib.Base.ByteOrder.ofBE (m.key l s).bytes.toList)).isSome
    footprint := TraceFootprint m
    abi := Results m fun l s _ t => m.abi l s t
    execution := Bounded m
    trace := PublicTrace m
    disclosure := Output m
    timing := PublicTiming m
    interaction := Interaction m }

end Quic.LowS
