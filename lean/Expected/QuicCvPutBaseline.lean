import Expected.QuicPut24Contract
import Reference.QuicCvPut

namespace Quic.CvPut

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8


def linkedEntry : Profile → Address
  | .linuxArm => 0x24db90
  | .linuxRV => 0x530d0
  | .linuxX86 => 0x23d9c0
  | .macosArm => 0x10000e9c0
  | .macosX86 => 0x10000f280
  | .windowsArm => 0x140017c70
  | .windowsX86 => 0x140019750

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24da88, 0x24fc0c]
  | .linuxRV => [0x52ffa, 0x54afe]
  | .linuxX86 => [0x23d8b2, 0x23fa4a]
  | .macosArm => [0x10000e8b8, 0x100010a3c]
  | .macosX86 => [0x10000f172, 0x10001130a]
  | .windowsArm => [0x140017b68, 0x140019cec]
  | .windowsX86 => [0x140019642, 0x14001b7da]

def atOffset (a : Address) (i : Nat) : Address := a + BitVec.ofNat 64 i

def continuation {p : Profile} (l : Load p) : Address := atOffset l.actualCall p.callLength

/-- The digest and unsupplied output contents are private. -/
structure Public where
  entry : Address
  resume : Address
  role : Address
  hash : Address
  output : Address
  sp : Address
  extent : Nat
  capacity : Nat
  server : Bool
  deriving DecidableEq

def roleRegion (k : Public) : Region := ⟨k.role, 8⟩
def hashRegion (k : Public) : Region := ⟨k.hash, 32⟩
def outputRegion (k : Public) : Region := ⟨k.output, k.extent⟩
def headerRegion (k : Public) : Region := ⟨k.output, 8⟩
def liveOutput (k : Public) : Region := ⟨atOffset k.output 8, requiredSize - 8⟩
def codeRegion (n : Nat) (k : Public) : Region := ⟨k.entry, n⟩
def stackRegion (p : Profile) (k : Public) : Region := ⟨k.sp, p.stack⟩
def readLoans (p : Profile) (n : Nat) (k : Public) : List Region :=
  [roleRegion k, hashRegion k, stackRegion p k, codeRegion n k]

structure Geometry (p : Profile) (n : Nat) (k : Public) : Prop where
  validOutput : (outputRegion k).Valid
  validReads : ∀ r ∈ readLoans p n k, r.Valid
  roleAligned : k.role.toNat % 8 = 0
  hashAligned : k.hash.toNat % 8 = 0
  outputAligned : k.output.toNat % 8 = 0
  minimumHeader : 8 ≤ k.capacity
  headerExtent : k.capacity ≤ k.extent
  separate : ∀ r ∈ readLoans p n k, (outputRegion k).Disjoint r
  resume : ¬ (codeRegion n k).Contains k.resume
  validResume : (⟨k.resume, if p = .linuxRV then 2 else if p.stack = 8 then 1 else 4⟩ : Region).Valid
  outputResume : (outputRegion k).Disjoint
    ⟨k.resume, if p = .linuxRV then 2 else if p.stack = 8 then 1 else 4⟩

structure Borrowed (p : Profile) (n : Nat) (k : Public) (outside : List (Region × Bool)) : Prop where
  write : ∀ r ∈ outside, AllowsConcurrent (outputRegion k) r.1 true r.2
  read : ∀ r ∈ outside, ∀ a ∈ readLoans p n k, AllowsConcurrent a r.1 false r.2

def wordOffsets : List Nat := (List.range 14).map fun i => 8 + 8 * i

def ByteStore (i : Nat) : Prop := 120 ≤ i ∧ i < requiredSize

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
    (∀ a w, e.read = some (a,w) →
      Within (headerRegion k) a w ∨ Within (roleRegion k) a w ∨
        Within (hashRegion k) a w ∨ Within (stackRegion p k) a w) ∧
    (∀ a w, e.write = some (a,w) → requiredSize ≤ k.capacity ∧
      Within (outputRegion k) a w ∧ Within (liveOutput k) a w)

def workBound (p : Profile) : Nat :=
  match p with
  | .linuxArm | .macosArm | .windowsArm => 192
  | .linuxX86 | .macosX86 | .windowsX86 => 208
  | .linuxRV => 288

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

def digest {p : Profile} (m : Model p) (k : Public) (s : m.State) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.byte s (atOffset k.hash i.val))

def result {p : Profile} (m : Model p) (k : Public) (s : m.State) : Nat × List UInt8 :=
  reference (UInt64.ofBitVec (m.word s k.role)) (digest m k s) k.capacity
    (snapshot (m.byte s) k.output k.extent)

def StatusAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.status t = BitVec.ofNat 64 (result m k s).1

def OutputAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  snapshot (m.byte t) k.output k.extent = (result m k s).2

def ByteIndependence {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  requiredSize ≤ k.capacity →
    snapshot (m.byte t) (atOffset k.output 8) (requiredSize - 8) =
      littleEndianWord partOffset ++ littleEndianWord liveCount ++
        signedBytes (UInt64.ofBitVec (m.word s k.role)) (digest m k s)

def Frame {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.frame s t ∧ ∀ a, ¬ (liveOutput k).Contains a → m.byte t a = m.byte s a

def Rollback {p : Profile} (m : Model p) (s t : m.State) : Prop :=
  m.status t ≠ 0 → ∀ a, m.byte t a = m.byte s a

def Disclosure {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  StatusAgrees m k s t ∧ OutputAgrees m k s t ∧ Frame m k s t

def requirements {p : Profile} (m : Model p) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Across m fun l s _ t => StatusAgrees m (m.key l s) s t
    capacity := Across m fun l s _ t => requiredSize ≤ (m.key l s).capacity → m.status t = 0
    output := Across m fun l s _ t => OutputAgrees m (m.key l s) s t
    independence := Across m fun l s _ t => ByteIndependence m (m.key l s) s t
    rollback := Across m fun _ s _ t => Rollback m s t
    commits := Across m fun l s _ t => Disclosure m (m.key l s) s t ∧ Rollback m s t
    footprint := Across m fun l s es t =>
      Borrowed p m.image.length (m.key l s) (m.outside s) ∧ Frame m (m.key l s) s t ∧
        ∀ e ∈ es, Safe p m.image.length (m.key l s) e
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun _ _ es _ => es.length ≤ workBound p
    trace := Pair m Eq
    disclosure := Across m fun l s _ t => Disclosure m (m.key l s) s t
    timing := ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum
    interaction := Across m fun l _ es _ => ∀ e ∈ es, m.ordinary l.actualEntry e }

end Quic.CvPut
