import Expected.QuicPut24Contract
import Expected.QuicCertMessageReference

namespace Quic.CertMessage

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- Entries in the seven linked builds of e854886a71aec46ffaa57647002ddd622e8b82cf. -/
def linkedEntry : Profile → Address
  | .linuxArm => 0x24d650
  | .linuxRV => 0x50a90
  | .linuxX86 => 0x23eed0
  | .macosArm => 0x10000e570
  | .macosX86 => 0x10000ed50
  | .windowsArm => 0x140017b50
  | .windowsX86 => 0x1400195a0

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24fda8, 0x250c64]
  | .linuxRV => [0x52a66, 0x53538]
  | .linuxX86 => [0x24172f, 0x24276b]
  | .macosArm => [0x100010cc8, 0x100011b84]
  | .macosX86 => [0x1000115af, 0x1000125eb]
  | .windowsArm => [0x14001a2a8, 0x14001b164]
  | .windowsX86 => [0x14001bdff, 0x14001ce3b]

def atOffset (a : Address) (i : Nat) : Address := a + BitVec.ofNat 64 i

def continuation {p : Profile} (l : Load p) : Address := atOffset l.actualCall p.callLength

def returnWidth : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 1
  | .linuxRV => 2
  | _ => 4

/-- Certificate contents and pre-call output contents are excluded from public controls. -/
structure Public where
  entry : Address
  resume : Address
  src : Address
  args : Address
  dst : Address
  written : Address
  sp : Address
  sourceExtent : Nat
  destinationExtent : Nat
  destinationOffset : Nat
  count : Nat
  deriving DecidableEq

def input (k : Public) : Address := k.src
def output (k : Public) : Address := atOffset k.dst k.destinationOffset
def size (k : Public) : Nat := messageSize k.count

def expectedStatus (k : Public) : Nat :=
  status k.count k.sourceExtent k.destinationOffset k.destinationExtent

def successful (k : Public) : Prop := expectedStatus k = 0

instance (k : Public) : Decidable (successful k) :=
  inferInstanceAs (Decidable (_ = _))

def srcRegion (k : Public) : Region := ⟨k.src, k.sourceExtent⟩
def argsRegion (k : Public) : Region := ⟨k.args, 32⟩
def dstRegion (k : Public) : Region := ⟨k.dst, k.destinationExtent⟩
def writtenRegion (k : Public) : Region := ⟨k.written, 8⟩
def stackRegion (p : Profile) (k : Public) : Region := ⟨k.sp, p.stack⟩
def codeRegion (n : Nat) (k : Public) : Region := ⟨k.entry, n⟩
def resumeRegion (p : Profile) (k : Public) : Region := ⟨k.resume, returnWidth p⟩
def inputRegion (k : Public) : Region := ⟨input k, if successful k then k.count else 0⟩
def outputRegion (k : Public) : Region := ⟨output k, if successful k then size k else 0⟩

def reads (p : Profile) (n : Nat) (k : Public) : List Region :=
  [srcRegion k, argsRegion k, stackRegion p k, codeRegion n k, resumeRegion p k]

structure Geometry (p : Profile) (n : Nat) (k : Public) : Prop where
  validReads : ∀ r ∈ reads p n k, r.Valid
  validDst : (dstRegion k).Valid
  validWritten : (writtenRegion k).Valid
  argsAligned : k.args.toNat % 8 = 0
  srcAligned : k.src.toNat % 8 = 0
  dstAligned : k.dst.toNat % 8 = 0
  writtenAligned : k.written.toNat % 8 = 0
  sourceExtentWord : k.sourceExtent < 2 ^ 64
  destinationExtentWord : k.destinationExtent < 2 ^ 64
  destinationSeparate : ∀ r ∈ reads p n k, (dstRegion k).Disjoint r
  writtenSeparate : ∀ r ∈ reads p n k, (writtenRegion k).Disjoint r
  outputsSeparate : (dstRegion k).Disjoint (writtenRegion k)
  resumeOutside : ¬ (codeRegion n k).Contains k.resume

structure Borrowed (p : Profile) (n : Nat) (k : Public)
    (outside : List (Region × Bool)) : Prop where
  dst : ∀ r ∈ outside, AllowsConcurrent (dstRegion k) r.1 true r.2
  written : ∀ r ∈ outside, AllowsConcurrent (writtenRegion k) r.1 true r.2
  input : ∀ r ∈ outside, ∀ a ∈ reads p n k, AllowsConcurrent a r.1 false r.2

structure Access where
  pc : Address
  width : Nat
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none
  deriving DecidableEq

def Within (r : Region) (a : Address) (w : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size

def Safe (p : Profile) (n : Nat) (k : Public) (e : Access) : Prop :=
  0 < e.width ∧ Within (codeRegion n k) e.pc e.width ∧
    (∀ a w, e.read = some (a, w) →
      Within (inputRegion k) a w ∨ Within (argsRegion k) a w ∨ Within (stackRegion p k) a w) ∧
    (∀ a w, e.write = some (a, w) →
      Within (outputRegion k) a w ∨ Within (writtenRegion k) a w)

def workBound (p : Profile) (count : Nat) : Nat :=
  64 + (if p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm then 4 else 6) * count

structure Model (p : Profile) where
  State : Type
  image : List UInt8
  entry : Load p → State → Prop
  key : Load p → State → Public
  outside : State → List (Region × Bool)
  run : Load p → State → List Access → State → Prop
  byte : State → Address → Byte
  word : State → Address → Word
  status : State → Word
  abi : Load p → State → State → Prop
  frame : State → State → Prop
  ordinary : Address → Access → Prop

def Across {p : Profile} (m : Model p) (Q : Load p → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → Q l s es t

def Pair {p : Profile} (m : Model p) (Q : List Access → List Access → Prop) : Prop :=
  ∀ l l' s s' es es' t t', m.entry l s → m.entry l' s' →
    m.run l s es t → m.run l' s' es' t' → m.key l s = m.key l' s' → Q es es'

def snapshot (read : Address → Byte) (base : Address) (count : Nat) : List UInt8 :=
  (List.range count).map fun i => UInt8.ofBitVec (read (atOffset base i))

def content {p : Profile} (m : Model p) (k : Public) (s : m.State) : List UInt8 :=
  snapshot (m.byte s) (input k) (inputRegion k).size

def OutputAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  successful k →
    m.word t k.written = BitVec.ofNat 64 (size k) ∧
      reference (content m k s) = .ok (snapshot (m.byte t) (output k) (size k))

def Frame {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.frame s t ∧ ∀ a, ¬ (writtenRegion k).Contains a → ¬ (outputRegion k).Contains a →
    m.byte t a = m.byte s a

def Independent {p : Profile} (m : Model p) : Prop :=
  ∀ l l' s s' es es' t t', m.entry l s → m.entry l' s' →
    m.run l s es t → m.run l' s' es' t' →
    let k := m.key l s
    let k' := m.key l' s'
    k = k' → content m k s = content m k' s' →
    m.status t = m.status t' ∧
      (successful k →
        m.word t k.written = m.word t' k'.written ∧
        snapshot (m.byte t) (output k) (size k) = snapshot (m.byte t') (output k') (size k'))

def requirements {p : Profile} (m : Model p) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Across m fun l s _ t => m.status t = BitVec.ofNat 64 (expectedStatus (m.key l s))
    capacity := Across m fun l s _ t =>
      let k := m.key l s
      (m.status t = 1 ↔ 0 < k.count ∧ k.count ≤ maxCertificate ∧ k.count ≤ k.sourceExtent ∧
        k.destinationOffset ≤ k.destinationExtent ∧ k.destinationExtent - k.destinationOffset < size k)
    output := WireAgrees ∧ Across m fun l s _ t => OutputAgrees m (m.key l s) s t
    independence := Independent m
    rollback := Across m fun _ s _ t => m.status t ≠ 0 → m.byte t = m.byte s
    commits := Across m fun _ _ es t => m.status t ≠ 0 → ∀ e ∈ es, e.write = none
    footprint := Across m fun l s es t =>
      let k := m.key l s
      Borrowed p m.image.length k (m.outside s) ∧ Frame m k s t ∧
        ∀ e ∈ es, Safe p m.image.length k e
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun l s es _ => es.length ≤ workBound p (m.key l s).count
    trace := Pair m Eq
    disclosure := Across m fun l s _ t =>
      m.status t = BitVec.ofNat 64 (expectedStatus (m.key l s)) ∧ OutputAgrees m (m.key l s) s t ∧ Frame m (m.key l s) s t
    timing := ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum
    interaction := Across m fun l _ es _ => ∀ e ∈ es, m.ordinary l.actualEntry e }

end Quic.CertMessage
