import Expected.QuicPut24Contract
import Reference.QuicDerIntPut

namespace Quic.DerIntPut

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def linkedEntry : Profile → Address
  | .linuxX86 => 0x23a540
  | .windowsX86 => 0x140015fd0
  | .macosX86 => 0x10000bb00
  | .linuxArm => 0x24aa10
  | .windowsArm => 0x140014870
  | .macosArm => 0x10000b5c0
  | .linuxRV => 0x50750

def linkedCalls : Profile → List Address
  | .linuxX86 => [0x23a5c0, 0x23a5d8]
  | .windowsX86 => [0x140016050, 0x140016068]
  | .macosX86 => [0x10000bb80, 0x10000bb98]
  | .linuxArm => [0x24aac0, 0x24aad8]
  | .windowsArm => [0x140014920, 0x140014938]
  | .macosArm => [0x10000b670, 0x10000b688]
  | .linuxRV => [0x507d8, 0x507ea]

def imageExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 95
  | .linuxRV => 84
  | _ => 120

def returnWidth : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 1
  | .linuxRV => 2
  | _ => 4

def callReturn {p : Profile} (l : Load p) : Address :=
  l.actualCall + BitVec.ofNat 64 p.callLength

def address (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset
def region (base : Address) (size : Nat) : Region := ⟨base, size⟩

def slice (read : Address → BitVec 8) (p : Address) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofBitVec (read p) :: slice read (p + 1) n

/-- The final octet is retained even if it is zero. -/
def skipped : List UInt8 → Nat
  | b :: c :: bs => if b = 0 then 1 + skipped (c :: bs) else 0
  | _ => 0

def padded (bytes : List UInt8) : Bool :=
  decide (128 ≤ ((bytes.drop (skipped bytes)).headD 0).toNat)

/-- The source's remaining bits and initial output contents are absent. -/
structure Public where
  entry : Address
  src : Address
  dst : Address
  written : Address
  stack : Address
  returnPC : Address
  skip : Nat
  pad : Bool
  deriving DecidableEq

def Public.prefixSize (p : Public) : Nat := if p.pad then 3 else 2

structure EntryGeometry (profile : Profile) (p : Public) : Prop where
  sourceValid : (region p.src 32).Valid
  destinationValid : (region p.dst 35).Valid
  writtenValid : (region p.written 8).Valid
  stackValid : (region p.stack profile.stack).Valid
  codeValid : (region p.entry (imageExtent profile)).Valid
  returnValid : (region p.returnPC (returnWidth profile)).Valid
  writtenAligned : p.written.toNat % 8 = 0
  destinationSource : (region p.dst 35).Disjoint (region p.src 32)
  destinationWritten : (region p.dst 35).Disjoint (region p.written 8)
  destinationStack : (region p.dst 35).Disjoint (region p.stack profile.stack)
  destinationImage : (region p.dst 35).Disjoint (region p.entry (imageExtent profile))
  destinationReturn : (region p.dst 35).Disjoint (region p.returnPC (returnWidth profile))
  writtenSource : (region p.written 8).Disjoint (region p.src 32)
  writtenStack : (region p.written 8).Disjoint (region p.stack profile.stack)
  writtenImage : (region p.written 8).Disjoint (region p.entry (imageExtent profile))
  writtenReturn : (region p.written 8).Disjoint (region p.returnPC (returnWidth profile))

structure Access where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def event (base : Address) (offset : Nat) (read write : Option (Address × Nat) := none) :
    Access := ⟨address base offset, read, write⟩

def sites (base : Address) (offsets : List Nat) : List Access :=
  offsets.map (fun off => event base off)

def readAt (base : Address) (offset : Nat) (p : Address) (size : Nat) : Access :=
  event base offset (some (p, size)) none

def writeAt (base : Address) (offset : Nat) (p : Address) (size : Nat) : Access :=
  event base offset none (some (p, size))

def traceX86 (p : Public) : List Access :=
  let b := p.entry
  let rd := fun off i => readAt b off (address p.src i) 1
  let wr := fun off i => writeAt b off (address p.dst i) 1
  sites b [0] ++
  (List.range p.skip).flatMap (fun i => rd 5 i :: sites b [8, 11, 13, 15, 17, 21, 24]) ++
  rd 5 p.skip :: (sites b ([8, 11] ++ if p.skip = 31 then [] else [13, 15]) ++
  sites b [26] ++ [wr 32 0] ++ sites b [35, 38, 41, 45, 50] ++
  (if p.pad then wr 52 2 :: sites b [55, 59] else []) ++
  [wr 63 1, event b 67, writeAt b 71 p.written 8] ++
  (List.range (32 - p.skip)).flatMap (fun i =>
    [rd 74 (p.skip + i), wr 77 (p.prefixSize + i)] ++ sites b [79, 83, 87, 90]) ++
  [event b 92, readAt b 94 p.stack 8])

def traceArm (p : Public) : List Access :=
  let b := p.entry
  let rd := fun off i => readAt b off (address p.src i) 1
  let wr := fun off i => writeAt b off (address p.dst i) 1
  sites b [0] ++
  (List.range p.skip).flatMap (fun i => rd 4 i :: sites b [8, 12, 16, 20, 24, 28]) ++
  rd 4 p.skip :: (sites b ([8, 12] ++ if p.skip = 31 then [] else [16]) ++
  sites b [32] ++ [wr 36 0] ++ sites b [40, 44, 48] ++
  (if p.pad then [wr 52 2, event b 56, wr 60 1, event b 64, event b 68]
    else [wr 72 1, event b 76]) ++
  [event b 80, writeAt b 84 p.written 8] ++
  (List.range (32 - p.skip)).flatMap (fun i =>
    [rd 88 (p.skip + i), wr 92 (p.prefixSize + i)] ++ sites b [96, 100, 104, 108]) ++
  sites b [112, 116])

def traceRV (p : Public) : List Access :=
  let b := p.entry
  let rd := fun off i => readAt b off (address p.src i) 1
  let wr := fun off i => writeAt b off (address p.dst i) 1
  sites b [0, 4] ++
  (List.range p.skip).flatMap (fun i => rd 6 i :: sites b [10, 14, 16, 18, 20]) ++
  rd 6 p.skip :: (sites b ([10] ++ if p.skip = 31 then [] else [14]) ++
  [event b 22, wr 24 0] ++ sites b [28, 30, 34] ++
  (if p.pad then [wr 38 2, event b 42, wr 44 1, event b 48, event b 50]
    else [wr 52 1, event b 56]) ++
  [event b 58, writeAt b 60 p.written 8] ++
  (List.range (32 - p.skip)).flatMap (fun i =>
    [rd 62 (p.skip + i), wr 66 (p.prefixSize + i)] ++ sites b [70, 72, 74, 76]) ++
  sites b [78, 80])

def trace : Profile → Public → List Access
  | .linuxX86 | .windowsX86 | .macosX86 => traceX86
  | .linuxRV => traceRV
  | _ => traceArm

def Inside (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

def AllowsRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside (region p.src 32) a w ∨ Inside (region p.stack profile.stack) a w

def AllowsWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside (region p.dst 35) a w ∨ Inside (region p.written 8) a w

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  entry : Load profile → State → Prop
  key : Load profile → State → Public
  run : Load profile → State → List Access → State → Prop
  before : State → Address → BitVec 8
  word : State → Address → BitVec 64
  status : State → BitVec 64
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  ordinary : Address → List Address

def Model.input {profile : Profile} (m : Model profile) (l : Load profile) (s : m.State) :=
  slice (m.before s) (m.key l s).src 32

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → m.State → Prop) : Prop :=
  ∀ load s t events, m.entry load s → m.run load s events t → P load s t

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s t =>
    let p := m.key l s
    let encoded := reference (m.input l s)
    encoded.length ≤ 35 ∧ m.word t p.written = BitVec.ofNat 64 encoded.length ∧
    slice (m.before t) p.dst encoded.length = encoded ∧
    (∀ a, ¬ (region p.dst encoded.length).Contains a →
      ¬ (region p.written 8).Contains a → m.before t a = m.before s a) ∧ m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s t l' s' t' observation observation', m.entry l s → m.entry l' s' →
    m.input l s = m.input l' s' → m.run l s observation t → m.run l' s' observation' t' →
    let p := m.key l s
    let p' := m.key l' s'
    let n := (reference (m.input l s)).length
    m.word t p.written = m.word t' p'.written ∧
    slice (m.before t) p.dst n = slice (m.before t') p'.dst n

def TraceFootprint {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s events t, m.entry l s → m.run l s events t → ∀ e ∈ events,
    (region (m.key l s).entry (imageExtent profile)).Contains e.pc ∧
    AllowsRead profile (m.key l s) e.read ∧ AllowsWrite (m.key l s) e.write

/-- The x86-64 trace reaches 273 retirements for 31 leading zero bytes followed by 0x80.
The bound for the other profiles stays at 272. -/
def retirementBound : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 273
  | _ => 272

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ l s, m.entry l s → ∃ events t, m.run l s events t) ∧
  ∀ l s events t, m.entry l s → m.run l s events t → events.length ≤ retirementBound profile

def TraceCorrect {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s events t, m.entry l s → m.run l s events t → events = trace profile (m.key l s)

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s t l' s' t' events events', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s events t → m.run l' s' events' t' → events = events'

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l s t l' s' t' events events',
    m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s events t → m.run l' s' events' t' → (events.map charge).sum = (events'.map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s events t, m.entry l s → m.run l s events t →
    (events.filterMap fun e => if e.pc ∈ m.ordinary (m.key l s).entry
      then none else some ExternalAction.os) = []

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Results m fun _ _ t => m.status t = 0
    capacity := Results m fun _ _ t => m.status t ≠ 1
    output := Output m
    independence := Independent m
    rollback := Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s
    commits := Results m fun _ _ t => m.status t = 0
    footprint := TraceFootprint m
    abi := Results m m.abi
    execution := Bounded m
    trace := TraceCorrect m ∧ PublicTrace m
    disclosure := Output m
    timing := PublicTiming m
    interaction := Interaction m }

end Quic.DerIntPut
