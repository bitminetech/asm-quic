import Expected.QuicPut24Contract
import Expected.QuicStreamCreditReference

namespace Quic.StreamCredit

open Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)

def linkedEntry : Profile → Address
  | .linuxArm => 0x254a10
  | .macosArm => 0x1000154c0
  | .windowsArm => 0x14001e770
  | .linuxX86 => 0x244660
  | .macosX86 => 0x100015b20
  | .windowsX86 => 0x14001fff0
  | .linuxRV => 0x58d80

def linkedCalls : Profile → List Address
  | .linuxArm => [0x25497c]
  | .macosArm => [0x10001542c]
  | .windowsArm => [0x14001dfec, 0x14001e228]
  | .linuxX86 => [0x2445ce]
  | .macosX86 => [0x100015a8e]
  | .windowsX86 => [0x14001ff5e]
  | .linuxRV => [0x58ce2]

/-- RV64 fetches four bytes at the final compressed instruction. -/
def imageExtent : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 152
  | .linuxX86 | .macosX86 | .windowsX86 => 169
  | .linuxRV => 138

def address (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

def returnPC {profile : Profile} (l : Load profile) : Address :=
  address l.actualCall profile.callLength

structure Buffers where
  config : Address
  connection : Address
  stream : Address
  deriving DecidableEq

def Buffers.configRegion (b : Buffers) : Region := ⟨b.config, configSize⟩
def Buffers.connectionRegion (b : Buffers) : Region := ⟨b.connection, connectionSize⟩
def Buffers.streamRegion (b : Buffers) : Region := ⟨b.stream, streamSize⟩

/-- Other bytes in the config and slots can differ across calls. -/
structure Public where
  entry : Address
  returnPC : Address
  stack : Address
  buffers : Buffers
  state : State
  windows : Windows
  deriving DecidableEq

def readState (read : Address → Word) (b : Buffers) : State :=
  ⟨⟨read (address b.stream streamDoneOffset), read (address b.stream streamMaxOffset),
      read (address b.stream streamFlagsOffset)⟩,
    read (address b.stream streamFinalOffset),
    ⟨read (address b.connection connectionDoneOffset), read (address b.connection connectionMaxOffset),
      read (address b.connection connectionFlagsOffset)⟩⟩

def readWindows (read : Address → Word) (b : Buffers) : Windows :=
  ⟨read (address b.config configStreamOffset), read (address b.config configConnectionOffset)⟩

def readAddresses (b : Buffers) : List Address :=
  [address b.config configConnectionOffset, address b.config configStreamOffset,
    address b.stream streamFlagsOffset, address b.stream streamDoneOffset,
    address b.stream streamFinalOffset, address b.stream streamMaxOffset,
    address b.connection connectionFlagsOffset, address b.connection connectionMaxOffset,
    address b.connection connectionDoneOffset]

def writeAddresses (b : Buffers) : List Address :=
  [address b.stream streamMaxOffset, address b.stream streamFlagsOffset,
    address b.connection connectionMaxOffset, address b.connection connectionFlagsOffset]

def codeRegion (profile : Profile) (p : Public) : Region := ⟨p.entry, imageExtent profile⟩

def mutableWords (p : Public) : List Region :=
  (writeAddresses p.buffers).map (fun a => ⟨a, 8⟩)

/-- The two slots are exclusive writable state and config is immutable input. -/
structure Geometry (profile : Profile) (p : Public) : Prop where
  codeValid : (codeRegion profile p).Valid
  streamValid : p.buffers.streamRegion.Valid
  connectionValid : p.buffers.connectionRegion.Valid
  configValid : p.buffers.configRegion.Valid
  stackValid : (Region.mk p.stack profile.stack).Valid
  streamAligned : p.buffers.stream.toNat % 8 = 0
  connectionAligned : p.buffers.connection.toNat % 8 = 0
  configAligned : p.buffers.config.toNat % 8 = 0
  creditValid : valid p.windows p.state
  separate : List.Pairwise Region.Disjoint
    [p.buffers.streamRegion, p.buffers.connectionRegion, p.buffers.configRegion,
      codeRegion profile p, ⟨p.stack, profile.stack⟩,
      ⟨p.returnPC, if profile.stack = 8 then 1 else 4⟩]

structure Access where
  pc : Address
  fetchWidth : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def Fits (r : Region) (a : Address) (w : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size

def Allowed (profile : Profile) (p : Public) (a : Access) : Prop :=
  Fits (codeRegion profile p) a.pc a.fetchWidth ∧
  (match a.read with
  | none => True
  | some (p', w) =>
    ((p' ∈ readAddresses p.buffers) ∧ w = 8) ∨
    (profile.stack = 8 ∧ p' = p.stack ∧ w = 8)) ∧
  (match a.write with
  | none => True
  | some (p', w) => p' ∈ writeAddresses p.buffers ∧ w = 8)

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  entry : Load profile → State → Prop
  key : Load profile → State → Public
  run : Load profile → State → List Access → State → Prop
  byte : State → Address → BitVec 8
  word : State → Address → Word
  status : State → Word
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  effects : State → State → Prop

def Across {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → P l s es t

def OutcomeAgrees {profile : Profile} (m : Model profile) (p : Public) (t : m.State) : Prop :=
  readState (m.word t) p.buffers = reference p.windows p.state

def Frame {profile : Profile} (m : Model profile) (p : Public) (s t : m.State) : Prop :=
  m.permissions s t ∧
  ∀ a, (∀ r ∈ mutableWords p, ¬ r.Contains a) → m.byte t a = m.byte s a

def Rollback {profile : Profile} (m : Model profile) (p : Public) (s t : m.State) : Prop :=
  m.status t ≠ status →
    ∀ a, p.buffers.streamRegion.Contains a ∨ p.buffers.connectionRegion.Contains a →
      m.byte t a = m.byte s a

def TracePublic {profile : Profile} (m : Model profile) : Prop :=
  ∀ l l' s s' es es' t t',
    m.entry l s → m.entry l' s' → m.run l s es t → m.run l' s' es' t' →
      m.key l s = m.key l' s' → es = es'

def TimingPublic {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l l' s s' es es' t t',
    m.entry l s → m.entry l' s' → m.run l s es t → m.run l' s' es' t' →
      m.key l s = m.key l' s' → (es.map charge).sum = (es'.map charge).sum

def requirements {profile : Profile} (m : Model profile) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Across m fun _ _ _ t => m.status t = status
    capacity := Across m fun _ _ _ t => m.status t ≠ 1
    output := Across m fun l s _ t => OutcomeAgrees m (m.key l s) t
    independence := ∀ l l' s s' es es' t t',
      m.entry l s → m.entry l' s' → m.run l s es t → m.run l' s' es' t' →
        let p := m.key l s
        m.key l' s' = p → readState (m.word t) p.buffers = readState (m.word t') p.buffers
    rollback := Across m fun l s _ t => Rollback m (m.key l s) s t
    commits := Across m fun l s _ t => OutcomeAgrees m (m.key l s) t ∧
      Rollback m (m.key l s) s t
    footprint := Across m fun l s es t => Frame m (m.key l s) s t ∧
      ∀ a ∈ es, Allowed profile (m.key l s) a
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun _ _ es _ => es.length ≤ 43
    trace := TracePublic m
    disclosure := Across m fun l s _ t => OutcomeAgrees m (m.key l s) t ∧
      Frame m (m.key l s) s t
    timing := TimingPublic m
    interaction := Across m fun _ s _ t => m.effects s t }

end Quic.StreamCredit
