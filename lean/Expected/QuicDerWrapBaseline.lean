import Expected.QuicPut24Contract
import Requirements.QuicDerWrap

namespace Quic.DerWrap

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- Linked entries checked against the seven target builds. -/
def linkedEntry : Profile → Address
  | .linuxArm => 0x24c350
  | .linuxRV => 0x51a80
  | .linuxX86 => 0x23c040
  | .macosArm => 0x10000d200
  | .macosX86 => 0x10000d9c0
  | .windowsArm => 0x1400164b0
  | .windowsX86 => 0x140017e90

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24c644, 0x24c690, 0x24c6e0, 0x24c734, 0x24c780, 0x24c7d0,
      0x24c820, 0x24c870, 0x24cad8, 0x24cc40, 0x24cc90]
  | .linuxRV => [0x51d38, 0x51d7c, 0x51dc4, 0x51e12, 0x51e54, 0x51e9c,
      0x51ee4, 0x51f2c, 0x52162, 0x522aa, 0x522f8]
  | .linuxX86 => [0x23c34d, 0x23c3cc, 0x23c449, 0x23c4cf, 0x23c549, 0x23c5c6,
      0x23c643, 0x23c6c0, 0x23c910, 0x23caaa, 0x23cb2b]
  | .macosArm => [0x10000d4f4, 0x10000d540, 0x10000d590, 0x10000d5e4, 0x10000d630, 0x10000d680,
      0x10000d6d0, 0x10000d720, 0x10000d988, 0x10000daf0, 0x10000db40]
  | .macosX86 => [0x10000dccd, 0x10000dd4c, 0x10000ddc9, 0x10000de4f, 0x10000dec9, 0x10000df46,
      0x10000dfc3, 0x10000e040, 0x10000e290, 0x10000e42a, 0x10000e4ab]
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
