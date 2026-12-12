import Expected.QuicPut24Contract
import Requirements.QuicDerWrap

namespace Quic.DerWrap

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- Entries for the seven linked builds of 36c6742be47cb66c7d4a8d10d11d2b3183851433. -/
def linkedEntry : Profile → Address
  | .linuxArm => 0x24c2c0
  | .linuxRV => 0x51ab0
  | .linuxX86 => 0x23c030
  | .macosArm => 0x10000cfb0
  | .macosX86 => 0x10000d7b0
  | .windowsArm => 0x140016260
  | .windowsX86 => 0x140017c80

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24c5b4, 0x24c600, 0x24c650, 0x24c6a4, 0x24c6f0, 0x24c740,
      0x24c790, 0x24c7e0, 0x24ca48, 0x24cbb0, 0x24cc00]
  | .linuxRV => [0x51d68, 0x51dac, 0x51df4, 0x51e42, 0x51e84, 0x51ecc,
      0x51f14, 0x51f5c, 0x52192, 0x522da, 0x52328]
  | .linuxX86 => [0x23c33d, 0x23c3bc, 0x23c439, 0x23c4bf, 0x23c539, 0x23c5b6,
      0x23c633, 0x23c6b0, 0x23c900, 0x23ca9a, 0x23cb1b]
  | .macosArm => [0x10000d2a4, 0x10000d2f0, 0x10000d340, 0x10000d394, 0x10000d3e0, 0x10000d430,
      0x10000d480, 0x10000d4d0, 0x10000d738, 0x10000d8a0, 0x10000d8f0]
  | .macosX86 => [0x10000dabd, 0x10000db3c, 0x10000dbb9, 0x10000dc3f, 0x10000dcb9, 0x10000dd36,
      0x10000ddb3, 0x10000de30, 0x10000e080, 0x10000e21a, 0x10000e29b]
  | .windowsArm => [0x140016554, 0x1400165a0, 0x1400165f0, 0x140016644, 0x140016690, 0x1400166e0,
      0x140016730, 0x140016780, 0x1400169e8, 0x140016b50, 0x140016ba0]
  | .windowsX86 => [0x140017f8d, 0x14001800c, 0x140018089, 0x14001810f, 0x140018189, 0x140018206,
      0x140018283, 0x140018300, 0x140018550, 0x1400186ea, 0x14001876b]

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
