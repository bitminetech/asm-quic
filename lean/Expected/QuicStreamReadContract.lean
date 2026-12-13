import Expected.QuicPut24Contract
import Reference.QuicStreamRead

namespace Quic.StreamRead

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

def address (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

def continuation {p : Profile} (l : Load p) : Address := address l.actualCall p.callLength

structure Public where
  entry : Address
  resume : Address
  sp : Address
  stream : Address
  arena : Address
  request : Address
  extents : Address
  dst : Address
  values : Request
  queue : Queue
  deriving DecidableEq

def keyOf {p : Profile} (l : Load p) (sp stream arena request extents dst : Address)
    (read : Address → Word) : Public :=
  ⟨l.actualEntry, continuation l, sp, stream, arena, request, extents, dst,
    ⟨(read request).toNat, (read (address request 8)).toNat,
      (read (address extents 16)).toNat, (read (address extents 8)).toNat,
      (read extents).toNat⟩,
    ⟨(read (address stream 72)).toNat, (read (address stream 88)).toNat,
      (read (address stream 96)).toNat⟩⟩

def linkedEntry : Profile → Address
  | .linuxArm => 0x259000
  | .macosArm => 0x100019d30
  | .windowsArm => 0x140022fe0
  | .linuxX86 => 0x249130
  | .macosX86 => 0x10001a8f0
  | .windowsX86 => 0x140024dc0
  | .linuxRV => 0x5c7a0

def linkedCall : Profile → Address
  | .linuxArm => 0x258f84
  | .macosArm => 0x100019cb4
  | .windowsArm => 0x140022f64
  | .linuxX86 => 0x2490ac
  | .macosX86 => 0x10001a86c
  | .windowsX86 => 0x140024d3c
  | .linuxRV => 0x5c730

def streamRegion (k : Public) : Region := ⟨k.stream, 352⟩
def requestRegion (k : Public) : Region := ⟨k.request, 16⟩
def extentsRegion (k : Public) : Region := ⟨k.extents, 24⟩
def arenaRegion (k : Public) : Region := ⟨k.arena, k.values.arenaExtent⟩
def destinationRegion (k : Public) : Region := ⟨k.dst, k.values.destinationExtent⟩
def stackRegion (p : Profile) (k : Public) : Region := ⟨k.sp, p.stack⟩

def imageLength : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 264
  | .linuxX86 | .macosX86 | .windowsX86 => 237
  | .linuxRV => 192

def fetchLength : Profile → Nat
  | .linuxRV => 194
  | p => imageLength p

def codeRegion (p : Profile) (k : Public) : Region := ⟨k.entry, fetchLength p⟩

def dataLoans (p : Profile) (k : Public) : List Region :=
  [streamRegion k, requestRegion k, extentsRegion k, arenaRegion k, stackRegion p k]

def readLoans (p : Profile) (k : Public) : List Region := codeRegion p k :: dataLoans p k

def destination (k : Public) : Region :=
  if k.values.destinationStart + k.values.count ≤ k.values.destinationExtent then
    ⟨address k.dst k.values.destinationStart, k.values.count⟩
  else ⟨k.dst, 0⟩

structure Geometry (p : Profile) (k : Public) : Prop where
  validDestination : (destinationRegion k).Valid
  validReads : ∀ r ∈ readLoans p k, r.Valid
  aligned : ∀ a ∈ [k.stream, k.request, k.extents, k.arena, k.dst], a.toNat % 8 = 0
  separate : ∀ r ∈ readLoans p k, (destinationRegion k).Disjoint r
  resume : ¬ (codeRegion p k).Contains k.resume

structure Borrowed (p : Profile) (k : Public) (outside : List (Region × Bool)) : Prop where
  output : ∀ r ∈ outside, AllowsConcurrent (destinationRegion k) r.1 true r.2
  inputs : ∀ r ∈ outside, ∀ a ∈ readLoans p k, AllowsConcurrent a r.1 false r.2

structure Access where
  pc : Address
  width : Nat
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none
  deriving DecidableEq

def Within (r : Region) (a : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + width ≤ r.base.toNat + r.size

def Safe (p : Profile) (k : Public) (e : Access) : Prop :=
  0 < e.width ∧ Within (codeRegion p k) e.pc e.width ∧
    (∀ a w, e.read = some (a, w) → 0 < w ∧ ∃ r ∈ dataLoans p k, Within r a w) ∧
    (∀ a w, e.write = some (a, w) → w = 1 ∧ Within (destination k) a w)

/-- Chunk visits depend on protected metadata even on an invocation that
    later fails. The new budget does not depend on payload bytes. -/
inductive Reaches (k : Public) (metadata : Nat → Chunk) : Nat → Nat → Prop
  | head : Reaches k metadata k.queue.head (k.queue.written - k.queue.base)
  | next {link remaining} : Reaches k metadata link remaining →
      headerFits k.values.arenaExtent link →
      chunkFits k.values.arenaExtent link remaining (metadata link) →
      Reaches k metadata (metadata link).next (remaining - (metadata link).length)

def metadata (read : Address → Word) (arena : Address) (link : Nat) : Chunk :=
  ⟨(read (address arena link)).toNat, (read (address arena (link + 8))).toNat⟩

/-- For a reachable in-bounds header, both fields are public. A reachable
    valid payload loan belongs to this stream or is explicitly authorized
    for disclosure on its behalf. -/
structure Provenance (k : Public) (read : Address → Word)
    (publicHeader payloadLoan : Nat → Prop) : Prop where
  metadataPublic : destinationFits k.values → 0 < k.values.count → queueFits k.values k.queue →
    ∀ link remaining, Reaches k (metadata read k.arena) link remaining →
    headerFits k.values.arenaExtent link → publicHeader link
  payloadAuthorized : destinationFits k.values → 0 < k.values.count → queueFits k.values k.queue →
    ∀ link remaining, Reaches k (metadata read k.arena) link remaining →
    headerFits k.values.arenaExtent link →
    chunkFits k.values.arenaExtent link remaining (metadata read k.arena link) →
    ∀ i < (metadata read k.arena link).length, payloadLoan (link + 16 + i)

def snapshot (read : Address → Byte) (base : Address) (count : Nat) : List UInt8 :=
  (List.range count).map fun i => UInt8.ofBitVec (read (address base i))

def workBound (k : Public) : Nat := 64 + 24 * k.values.arenaExtent + 8 * k.values.count

structure Model (p : Profile) where
  State : Type
  image : List UInt8
  entry : Load p → State → Prop
  key : Load p → State → Public
  outside : State → List (Region × Bool)
  publicHeader : State → Nat → Prop
  payloadLoan : State → Nat → Prop
  run : Load p → State → List Access → State → Prop
  byte : State → Address → Byte
  word : State → Address → Word
  status : State → Word
  abi : Load p → State → State → Prop
  frame : State → State → Prop
  ordinary : Address → Access → Prop

def Across {p : Profile} (m : Model p) (Q : Load p → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → Q l s es t

def Agree {p : Profile} (m : Model p) (l : Load p) (s : m.State)
    (l' : Load p) (s' : m.State) : Prop :=
  let k := m.key l s
  k = m.key l' s' ∧
    ∀ link, m.publicHeader s link →
      metadata (m.word s) k.arena link = metadata (m.word s') k.arena link

def Pair {p : Profile} (m : Model p) (Q : List Access → List Access → Prop) : Prop :=
  ∀ l s es t l' s' es' t', m.entry l s → m.entry l' s' →
    m.run l s es t → m.run l' s' es' t' → Agree m l s l' s' → Q es es'

def result {p : Profile} (m : Model p) (k : Public) (s : m.State) : Result :=
  reference k.values k.queue (metadata (m.word s) k.arena)
    (fun i => UInt8.ofBitVec (m.byte s (address k.arena i)))

def StatusAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.status t = (result m k s).status.toBitVec

def OutputAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  ∀ bytes, result m k s = .copied bytes →
    snapshot (m.byte t) (destination k).base k.values.count = bytes

def MemoryFrame {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  ∀ a, ¬ (destination k).Contains a → m.byte t a = m.byte s a

def Disclosure {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  StatusAgrees m k s t ∧ OutputAgrees m k s t ∧ MemoryFrame m k s t

def requirements {p : Profile} (m : Model p) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Across m fun l s _ t => StatusAgrees m (m.key l s) s t
    capacity := Across m fun l s _ t =>
      destinationFits (m.key l s).values → m.status t ≠ 1
    output := Across m fun l s _ t => OutputAgrees m (m.key l s) s t
    independence := Across m fun l s es t =>
      OutputAgrees m (m.key l s) s t ∧
      ∀ e ∈ es, ∀ a w, e.read = some (a, w) →
        ∀ i < w, ¬ (destinationRegion (m.key l s)).Contains (address a i)
    rollback := Across m fun l s _ t => MemoryFrame m (m.key l s) s t
    commits := Across m fun l s _ t => Disclosure m (m.key l s) s t
    footprint := Across m fun l s es t =>
      Borrowed p (m.key l s) (m.outside s) ∧ m.frame s t ∧
        MemoryFrame m (m.key l s) s t ∧ ∀ e ∈ es, Safe p (m.key l s) e
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun l s es _ => es.length ≤ workBound (m.key l s)
    trace := Pair m Eq
    disclosure := Across m fun l s _ t =>
      let k := m.key l s
      Provenance k (m.word s) (m.publicHeader s) (m.payloadLoan s) ∧ Disclosure m k s t
    timing := ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum
    interaction := Across m fun l _ es _ => ∀ e ∈ es, m.ordinary l.actualEntry e }

end Quic.StreamRead
