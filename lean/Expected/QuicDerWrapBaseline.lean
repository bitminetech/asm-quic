import Expected.QuicPut24Contract
import Requirements.QuicDerWrap

namespace Quic.DerWrap

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- Linked entries checked against the seven target builds. -/
def linkedEntry : Profile → Address
  | .linuxArm => 0x24bfb0
  | .linuxRV => 0x4f620
  | .linuxX86 => 0x23d7c0
  | .macosArm => 0x10000ced0
  | .macosX86 => 0x10000d640
  | .windowsArm => 0x1400164b0
  | .windowsX86 => 0x140017e90

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24c2a4, 0x24c2f0, 0x24c340, 0x24c394, 0x24c3e0, 0x24c430,
      0x24c480, 0x24c4d0, 0x24c738, 0x24c8a0, 0x24c8f0]
  | .linuxRV => [0x4f8d8, 0x4f91c, 0x4f964, 0x4f9b2, 0x4f9f4, 0x4fa3c,
      0x4fa84, 0x4facc, 0x4fd02, 0x4fe4a, 0x4fe98]
  | .linuxX86 => [0x23dacd, 0x23db4c, 0x23dbc9, 0x23dc4f, 0x23dcc9, 0x23dd46,
      0x23ddc3, 0x23de40, 0x23e090, 0x23e22a, 0x23e2ab]
  | .macosArm => [0x10000d1c4, 0x10000d210, 0x10000d260, 0x10000d2b4, 0x10000d300, 0x10000d350,
      0x10000d3a0, 0x10000d3f0, 0x10000d658, 0x10000d7c0, 0x10000d810]
  | .macosX86 => [0x10000d94d, 0x10000d9cc, 0x10000da49, 0x10000dacf, 0x10000db49, 0x10000dbc6,
      0x10000dc43, 0x10000dcc0, 0x10000df10, 0x10000e0aa, 0x10000e12b]
  | .windowsArm => [0x1400167a4, 0x1400167f0, 0x140016840, 0x140016894, 0x1400168e0, 0x140016930,
      0x140016980, 0x1400169d0, 0x140016c38, 0x140016da0, 0x140016df0]
  | .windowsX86 => [0x14001819d, 0x14001821c, 0x140018299, 0x14001831f, 0x140018399, 0x140018416,
      0x140018493, 0x140018510, 0x140018760, 0x1400188fa, 0x14001897b]

def atOffset (a : Address) (i : Nat) : Address := a + BitVec.ofNat 64 i

def continuation {p : Profile} (l : Load p) : Address := atOffset l.actualCall p.callLength

def returnWidth : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 1
  | .linuxRV => 2
  | _ => 4

/-- The tag, contents, reserved argument bytes and initial outputs are absent. -/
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
  sourceOffset : Nat
  destinationOffset : Nat
  count : Nat
  deriving DecidableEq

def input (k : Public) : Address := atOffset k.src k.sourceOffset
def output (k : Public) : Address := atOffset k.dst k.destinationOffset
def size (k : Public) : Nat := headerSize k.count + k.count

def srcRegion (k : Public) : Region := ⟨k.src, k.sourceExtent⟩
def argsRegion (k : Public) : Region := ⟨k.args, 32⟩
def dstRegion (k : Public) : Region := ⟨k.dst, k.destinationExtent⟩
def writtenRegion (k : Public) : Region := ⟨k.written, 8⟩
def stackRegion (p : Profile) (k : Public) : Region := ⟨k.sp, p.stack⟩
def codeRegion (n : Nat) (k : Public) : Region := ⟨k.entry, n⟩
def resumeRegion (p : Profile) (k : Public) : Region := ⟨k.resume, returnWidth p⟩
def inputRegion (k : Public) : Region := ⟨input k, k.count⟩
def outputRegion (k : Public) : Region := ⟨output k, size k⟩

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
  countBound : k.count < 65536
  sourceFits : k.sourceOffset + k.count ≤ k.sourceExtent
  destinationFits : k.destinationOffset + size k ≤ k.destinationExtent
  sourceAddress : k.src.toNat + k.sourceOffset < 2 ^ 64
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
  40 + (if p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm then 4 else 6) * count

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
  snapshot (m.byte s) (input k) k.count

def tag {p : Profile} (m : Model p) (k : Public) (s : m.State) : UInt8 :=
  UInt8.ofBitVec (m.byte s k.args)

def OutputAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.word t k.written = BitVec.ofNat 64 (size k) ∧
    snapshot (m.byte t) (output k) (size k) = reference (tag m k s) (content m k s)

def Frame {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.frame s t ∧ ∀ a, ¬ (writtenRegion k).Contains a → ¬ (outputRegion k).Contains a →
    m.byte t a = m.byte s a

def Independent {p : Profile} (m : Model p) : Prop :=
  ∀ l l' s s' es es' t t', m.entry l s → m.entry l' s' →
    m.run l s es t → m.run l' s' es' t' →
    let k := m.key l s
    let k' := m.key l' s'
    content m k s = content m k' s' → tag m k s = tag m k' s' →
    m.word t k.written = m.word t' k'.written ∧
      snapshot (m.byte t) (output k) (size k) = snapshot (m.byte t') (output k') (size k')

def requirements {p : Profile} (m : Model p) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Across m fun _ _ _ t => m.status t = 0
    capacity := Across m fun _ _ _ t => m.status t ≠ 1
    output := HeaderAgrees ∧ Across m fun l s _ t => OutputAgrees m (m.key l s) s t
    independence := Independent m
    rollback := Across m fun _ s _ t => m.status t ≠ 0 → m.byte t = m.byte s
    commits := Across m fun _ _ _ t => m.status t = 0
    footprint := Across m fun l s es t =>
      let k := m.key l s
      Borrowed p m.image.length k (m.outside s) ∧ Frame m k s t ∧
        ∀ e ∈ es, Safe p m.image.length k e
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun l s es _ => es.length ≤ workBound p (m.key l s).count
    trace := Pair m Eq
    disclosure := Across m fun l s _ t =>
      m.status t = 0 ∧ OutputAgrees m (m.key l s) s t ∧ Frame m (m.key l s) s t
    timing := ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum
    interaction := Across m fun l _ es _ => ∀ e ∈ es, m.ordinary l.actualEntry e }

end Quic.DerWrap
