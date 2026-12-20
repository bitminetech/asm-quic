import Expected.QuicAppPending
import Expected.QuicPut24Contract

namespace Quic.Expected.AppPending.Baseline

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)
open Quic.Reference.AppPending (Word Connection Stream pending noSlot)

def linkedEntry : Profile → Address
  | .linuxArm => 0x258500
  | .macosArm => 0x100019420
  | .windowsArm => 0x140022a00
  | .linuxX86 => 0x24a210
  | .macosX86 => 0x10001a090
  | .windowsX86 => 0x1400248e0
  | .linuxRV => 0x59c70

def linkedCalls : Profile → List Address
  | .linuxArm => [0x257528, 0x257e44]
  | .macosArm => [0x100018448, 0x100018d64]
  | .windowsArm => [0x140021a28, 0x140022344]
  | .linuxX86 => [0x249268, 0x249b36]
  | .macosX86 => [0x1000190e8, 0x1000199b6]
  | .windowsX86 => [0x140023938, 0x140024206]
  | .linuxRV => [0x58e3e, 0x59654]

def imageExtent : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 288
  | .linuxX86 | .macosX86 | .windowsX86 => 286
  | .linuxRV => 272

def stepBound : Profile → Nat → Nat
  | .linuxArm | .macosArm | .windowsArm => fun n => 29 * n + 28
  | .linuxX86 | .macosX86 | .windowsX86 => fun n => 30 * n + 22
  | .linuxRV => fun n => 32 * n + 29

def address (base : Address) (off : Nat) : Address := base + BitVec.ofNat 64 off

def returnPC {profile : Profile} (load : Load profile) : Address :=
  address load.actualCall profile.callLength

def returnWidth : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 4
  | .linuxX86 | .macosX86 | .windowsX86 => 1
  | .linuxRV => 2

structure Arguments where
  state : Address
  stateBytes : Nat
  offset : Address
  selector : Address
  output : Address
  deriving DecidableEq

def Arguments.stateRegion (a : Arguments) : Region := ⟨a.state, a.stateBytes⟩
def Arguments.offsetRegion (a : Arguments) : Region := ⟨a.offset, 8⟩
def Arguments.selectorRegion (a : Arguments) : Region := ⟨a.selector, 8⟩
def Arguments.outputRegion (a : Arguments) : Region := ⟨a.output, 8⟩

/-- The flag word records traffic-key availability. Packet keys, payload,
other state bytes and the old output do not appear in the public inputs. -/
structure PublicConnection where
  state : Word
  applicationFlags : Word
  pendingFlags : Word
  retire : Word
  sent : Word
  limit : Word
  deriving DecidableEq

structure PublicSlot where
  next : Word
  id : Word
  flags : Word
  lostCount : BitVec 8
  sent : Word
  written : Word
  limit : Word
  deriving DecidableEq

structure Public where
  entry : Address
  returnPC : Address
  stack : Address
  args : Arguments
  connectionOffset : Word
  selector : Word
  streamOffset : Word
  head : Word
  connection : PublicConnection
  indices : List Word
  slots : List PublicSlot
  deriving DecidableEq

def Public.connectionAddress (p : Public) : Address := p.args.state + p.connectionOffset
def Public.tableAddress (p : Public) : Address := p.args.state + p.streamOffset

def publicInputs (base stop stack : Address) (a : Arguments) (mem : ByteMemory) (slots : List Word) : Public :=
  let connOffset := read64 mem a.offset
  let tableOffset := read64 mem (a.state + 928)
  let conn := a.state + connOffset
  let table := a.state + tableOffset
  let c := connection mem conn
  let streamView (i : Word) : PublicSlot :=
    let ptr := slotAddress table i
    let s := stream mem ptr
    ⟨read64 mem (ptr + 24), s.id, s.flags, mem (ptr + 128), s.sent, s.written, s.limit⟩
  ⟨base, stop, stack, a, connOffset, read64 mem a.selector, tableOffset,
    read64 mem (conn + 2184), ⟨c.state, c.keys, c.flags, c.retire, c.sent, c.limit⟩,
    slots, slots.map streamView⟩

def PublicConnection.reference (c : PublicConnection) : Connection :=
  ⟨c.state, c.applicationFlags, c.pendingFlags, c.retire, c.sent, c.limit⟩

def PublicSlot.reference (s : PublicSlot) : Stream :=
  ⟨s.id, s.flags, s.lostCount.zeroExtend 64, s.sent, s.written, s.limit⟩

def Public.expected (p : Public) : Word :=
  if pending p.connection.reference (p.slots.map PublicSlot.reference) p.selector then 1 else 0

def codeRegion (profile : Profile) (p : Public) : Region := ⟨p.entry, imageExtent profile⟩
def stackRegion (profile : Profile) (p : Public) : Region := ⟨p.stack, profile.stack⟩
def continuationRegion (profile : Profile) (p : Public) : Region := ⟨p.returnPC, returnWidth profile⟩

structure Access where
  pc : Address
  fetchWidth : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def Fits (r : Region) (a : Address) (w : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size

def connectionReadPlan (conn : Address) : List (Address × Nat) :=
  [8, 72, 224, 1336, 2112, 2120, 2184].map (fun i => (address conn i, 8))

def slotReadPlan (slot : Address) : List (Address × Nat) :=
  (([24, 32, 48, 96, 104, 120] : List Nat).map (fun i => (address slot i, 8))) ++ [(slot + 128, 1)]

def stateReadPlan (p : Public) : List (Address × Nat) :=
  (p.args.state + 928, 8) :: connectionReadPlan p.connectionAddress ++
    p.indices.flatMap (slotReadPlan ∘ slotAddress p.tableAddress)

def readPlan (profile : Profile) (p : Public) : List (Address × Nat) :=
  [(p.args.offset, 8), (p.args.selector, 8)] ++ stateReadPlan p ++
    (if profile.stack = 8 then [(p.stack, 8)] else [])

def Allowed (profile : Profile) (p : Public) (a : Access) : Prop :=
  Fits (codeRegion profile p) a.pc a.fetchWidth ∧
    (∀ read, a.read = some read → read ∈ readPlan profile p) ∧
    (∀ write, a.write = some write → write = (p.args.output, 8))

/-- All accesses are contained in nonwrapping, borrowed regions. State
ownership and slot-list shape are checked independently of the execution. -/
structure Geometry (profile : Profile) (p : Public) : Prop where
  stateValid : p.args.stateRegion.Valid
  offsetValid : p.args.offsetRegion.Valid
  selectorValid : p.args.selectorRegion.Valid
  outputValid : p.args.outputRegion.Valid
  codeValid : (codeRegion profile p).Valid
  stackValid : (stackRegion profile p).Valid
  continuationValid : (continuationRegion profile p).Valid
  aligned : ∀ a ∈ [p.args.state, p.args.offset, p.args.selector, p.args.output], a.toNat % 8 = 0
  layoutFits : ∀ item ∈ stateReadPlan p, Fits p.args.stateRegion item.1 item.2
  connectionFits : p.connectionOffset.toNat + 2520 ≤ p.args.stateBytes
  streamFits : ∀ i ∈ p.indices, p.streamOffset.toNat + i.toNat * 352 + 352 ≤ p.args.stateBytes
  acyclic : p.indices.Nodup
  outputSeparate : ∀ r ∈ [p.args.stateRegion, p.args.offsetRegion, p.args.selectorRegion,
    codeRegion profile p, stackRegion profile p, continuationRegion profile p],
    p.args.outputRegion.Disjoint r
  returnOutside : (codeRegion profile p).Disjoint (continuationRegion profile p)

/-- Portable connection and stream slots are live and the chain's elements
belong to the selected connection generation. The extent is supplied
independently of the bytes stored in the borrowed state. -/
structure OwnedState (mem : ByteMemory) (p : Public) : Prop where
  chain : Slots mem p.tableAddress p.head p.indices
  connection : ∃ connectionIndex : Nat,
    connectionIndex < (read64 mem (p.args.state + 920)).toNat ∧
    p.connectionOffset.toNat = (read64 mem (p.args.state + 912)).toNat + connectionIndex * 2520 ∧
    ((read64 mem p.connectionAddress) >>> 32).truncate 32 = 1 ∧
    ∀ index ∈ p.indices,
      let slot := slotAddress p.tableAddress index
      index.toNat < (read64 mem (p.args.state + 936)).toNat ∧
      ((read64 mem slot) >>> 32).truncate 32 = 1 ∧
      (read64 mem (slot + 8)).toNat = connectionIndex ∧
      (read64 mem (slot + 16)).truncate 32 = (read64 mem p.connectionAddress).truncate 32

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  entry : Load profile → Arguments → List Word → State → Prop
  key : Load profile → Arguments → List Word → State → Public
  run : Load profile → State → List Access → State → Prop
  bytes : State → ByteMemory
  status : State → Word
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  effects : State → State → Prop

def Across {profile : Profile} (m : Model profile)
    (P : Load profile → Arguments → List Word → m.State → List Access → m.State → Prop) : Prop :=
  ∀ load args slots before trace after, m.entry load args slots before → m.run load before trace after →
    P load args slots before trace after

def Frame {profile : Profile} (m : Model profile) (args : Arguments) (s t : m.State) : Prop :=
  m.permissions s t ∧ ∀ a, ¬args.outputRegion.Contains a → m.bytes t a = m.bytes s a

def OutcomeAgrees {profile : Profile} (m : Model profile) (args : Arguments) (slots : List Word)
    (s t : m.State) : Prop :=
  Outcome (m.bytes s) (m.bytes t) args.state args.offset args.selector args.output (m.status t) slots

def PriorIndependent {profile : Profile} (m : Model profile) : Prop :=
  ∀ load args slots s es t load' args' slots' s' es' t',
    m.entry load args slots s → m.entry load' args' slots' s' →
    m.run load s es t → m.run load' s' es' t' →
    m.key load args slots s = m.key load' args' slots' s' →
    read64 (m.bytes t) args.output = read64 (m.bytes t') args'.output

def TracePublic {profile : Profile} (m : Model profile) : Prop :=
  ∀ load args slots s es t load' args' slots' s' es' t',
    m.entry load args slots s → m.entry load' args' slots' s' →
    m.run load s es t → m.run load' s' es' t' →
    m.key load args slots s = m.key load' args' slots' s' → es = es'

def TimingPublic {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) load args slots s es t load' args' slots' s' es' t',
    m.entry load args slots s → m.entry load' args' slots' s' →
    m.run load s es t → m.run load' s' es' t' →
    m.key load args slots s = m.key load' args' slots' s' → (es.map charge).sum = (es'.map charge).sum

def requirements {profile : Profile} (m : Model profile) : Quic.Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Across m fun _ _ _ _ _ t => m.status t = 0
    capacity := Across m fun _ _ _ _ _ t => m.status t ≠ 1
    output := Across m fun _ args slots s _ t => OutcomeAgrees m args slots s t
    independence := PriorIndependent m
    rollback := Across m fun _ args _ s _ t => m.status t ≠ 0 →
      ∀ a, args.stateRegion.Contains a → m.bytes t a = m.bytes s a
    commits := Across m fun _ args slots s _ t => OutcomeAgrees m args slots s t
    footprint := Across m fun l args slots s es t =>
      Frame m args s t ∧ ∀ a ∈ es, Allowed profile (m.key l args slots s) a
    abi := Across m fun l _ _ s _ t => m.abi l s t
    execution := (∀ l args slots s, m.entry l args slots s → ∃ es t, m.run l s es t) ∧
      Across m fun _ _ slots _ es _ => es.length ≤ stepBound profile slots.length
    trace := TracePublic m
    disclosure := Across m fun _ args slots s _ t => OutcomeAgrees m args slots s t ∧ Frame m args s t
    timing := TimingPublic m
    interaction := Across m fun _ _ _ s _ t => m.effects s t }

end Quic.Expected.AppPending.Baseline
