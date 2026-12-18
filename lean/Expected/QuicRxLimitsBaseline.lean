import Expected.QuicPut24Contract
import Expected.QuicRxLimitsReference

namespace Quic.RxLimits

open Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)

def linkedEntry : Profile → Address
  | .linuxArm => 0x254000
  | .macosArm => 0x100014f20
  | .windowsArm => 0x14001e500
  | .linuxX86 => 0x245ab0
  | .macosX86 => 0x100015930
  | .windowsX86 => 0x140020180
  | .linuxRV => 0x56210

def linkedCalls : Profile → List Address
  | .linuxArm => [0x25411c, 0x25436c]
  | .macosArm => [0x10001503c, 0x10001528c]
  | .windowsArm => [0x14001e61c, 0x14001e86c]
  | .linuxX86 => [0x245bce, 0x245df7]
  | .macosX86 => [0x100015a4e, 0x100015c77]
  | .windowsX86 => [0x14002029e, 0x1400204c7]
  | .linuxRV => [0x562f0, 0x564ae]

/-- RV64 fetches four bytes at the final compressed instruction. -/
def imageExtent : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 160
  | .linuxX86 | .macosX86 | .windowsX86 => 148
  | .linuxRV => 112

def address (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

def returnPC {profile : Profile} (l : Load profile) : Address :=
  address l.actualCall profile.callLength

structure Buffers where
  stream : Address
  connection : Address
  request : Address
  output : Address
  deriving DecidableEq

def Buffers.streamRegion (b : Buffers) : Region := ⟨b.stream, streamSize⟩
def Buffers.connectionRegion (b : Buffers) : Region := ⟨b.connection, connectionSize⟩
def Buffers.requestRegion (b : Buffers) : Region := ⟨b.request, requestSize⟩
def Buffers.outputRegion (b : Buffers) : Region := ⟨b.output, outputSize⟩

/-- The receive-credit fields, arguments, code base, and return target are public. -/
structure Public where
  entry : Address
  returnPC : Address
  stack : Address
  buffers : Buffers
  state : ReceiveState
  request : Request
  deriving DecidableEq

def readState (read : Address → Word) (b : Buffers) : ReceiveState :=
  ⟨read (address b.stream streamSeenOffset), read (address b.stream streamFinalOffset),
   read (address b.stream streamMaxOffset), read (address b.connection connectionSeenOffset),
   read (address b.connection connectionMaxOffset)⟩

def readRequest (read : Address → Word) (b : Buffers) : Request :=
  ⟨read (address b.request requestEndOffset), read (address b.request requestFinalOffset)⟩

def codeRegion (profile : Profile) (p : Public) : Region := ⟨p.entry, imageExtent profile⟩

def mutableWords (p : Public) : List Region :=
  [⟨address p.buffers.stream streamSeenOffset, 8⟩, ⟨address p.buffers.stream streamFinalOffset, 8⟩,
   ⟨address p.buffers.connection connectionSeenOffset, 8⟩]

/-- State and output are exclusive writable borrows, separate from code,
the live call frame, all other buffers, and the caller's continuation. -/
structure Geometry (profile : Profile) (p : Public) : Prop where
  codeValid : (codeRegion profile p).Valid
  streamValid : p.buffers.streamRegion.Valid
  connectionValid : p.buffers.connectionRegion.Valid
  requestValid : p.buffers.requestRegion.Valid
  outputValid : p.buffers.outputRegion.Valid
  stackValid : (Region.mk p.stack profile.stack).Valid
  streamAligned : p.buffers.stream.toNat % 8 = 0
  connectionAligned : p.buffers.connection.toNat % 8 = 0
  requestAligned : p.buffers.request.toNat % 8 = 0
  outputAligned : p.buffers.output.toNat % 8 = 0
  separate : List.Pairwise Region.Disjoint
    [p.buffers.streamRegion, p.buffers.connectionRegion, p.buffers.requestRegion,
      p.buffers.outputRegion, codeRegion profile p, ⟨p.stack, profile.stack⟩,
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
    Fits p.buffers.streamRegion p' w ∨ Fits p.buffers.connectionRegion p' w ∨
    Fits p.buffers.requestRegion p' w ∨ Fits ⟨p.stack, profile.stack⟩ p' w) ∧
  (match a.write with
  | none => True
  | some (p', w) => Fits p.buffers.outputRegion p' w ∨
    ∃ r ∈ mutableWords p, Fits r p' w)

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
  let spec := reference p.state p.request
  m.word t p.buffers.output = spec.decision.transportError ∧
  readState (m.word t) p.buffers = spec.state

def Frame {profile : Profile} (m : Model profile) (p : Public) (s t : m.State) : Prop :=
  m.permissions s t ∧
  ∀ a, ¬ p.buffers.outputRegion.Contains a →
    (∀ r ∈ mutableWords p, ¬ r.Contains a) → m.byte t a = m.byte s a

def Rejection {profile : Profile} (m : Model profile) (p : Public) (s t : m.State) : Prop :=
  (reference p.state p.request).decision ≠ .accepted →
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
        m.key l' s' = p → m.word t p.buffers.output = m.word t' p.buffers.output
    rollback := Across m fun l s _ t => Rejection m (m.key l s) s t
    commits := Across m fun l s _ t => OutcomeAgrees m (m.key l s) t ∧
      Rejection m (m.key l s) s t
    footprint := Across m fun l s es t => Frame m (m.key l s) s t ∧
      ∀ a ∈ es, Allowed profile (m.key l s) a
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun _ _ es _ => es.length ≤ 40
    trace := TracePublic m
    disclosure := Across m fun l s _ t => OutcomeAgrees m (m.key l s) t ∧
      Frame m (m.key l s) s t
    timing := TimingPublic m
    interaction := Across m fun _ s _ t => m.effects s t }

end Quic.RxLimits
