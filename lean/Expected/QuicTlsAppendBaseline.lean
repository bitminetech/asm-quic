import Expected.QuicPut24Contract
import Expected.QuicTlsAppendReference

namespace Quic.TlsAppend

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

def linkedEntry : Profile → Address
  | .linuxArm => 0x24ce48
  | .macosArm => 0x10000dcf8
  | .windowsArm => 0x140016fa8
  | .linuxX86 => 0x23cca4
  | .macosX86 => 0x10000e624
  | .windowsX86 => 0x140018af4
  | .linuxRV => 0x524b8

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24d73c, 0x251160, 0x25119c, 0x2512b0, 0x25131c, 0x25134c, 0x2513d8]
  | .macosArm => [0x10000e5ec, 0x100012010, 0x10001204c, 0x100012160, 0x1000121cc, 0x1000121fc, 0x100012288]
  | .windowsArm => [0x14001789c, 0x14001b2c0, 0x14001b2fc, 0x14001b410, 0x14001b47c, 0x14001b4ac, 0x14001b538]
  | .linuxX86 => [0x23d4d7, 0x24115c, 0x2411b1, 0x241310, 0x24139c, 0x2413e4, 0x24147f]
  | .macosX86 => [0x10000ee57, 0x100012adc, 0x100012b31, 0x100012c90, 0x100012d1c, 0x100012d64, 0x100012dff]
  | .windowsX86 => [0x140019327, 0x14001cfac, 0x14001d001, 0x14001d160, 0x14001d1ec, 0x14001d234, 0x14001d2cf]
  | .linuxRV => [0x52c62, 0x55aa4, 0x55ad4, 0x55b9a, 0x55bec, 0x55c10, 0x55c76]

def imageLength : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 80
  | .linuxX86 | .macosX86 | .windowsX86 => 68
  | .linuxRV => 88

def atOffset (a : Address) (i : Nat) : Address := a + BitVec.ofNat 64 i

def continuation {p : Profile} (l : Load p) : Address := atOffset l.actualCall p.callLength

/-- Payload bytes and unrelated register values are absent from public controls. -/
structure Public where
  entry : Address
  resume : Address
  state : Address
  src : Address
  length : Address
  sp : Address
  extent : Nat
  used : Nat
  count : Nat
  sourceBase : Option Address := none
  sourceOffset : Nat := 0
  deriving DecidableEq

def stateRegion (k : Public) : Region := ⟨k.state, 8 + capacity⟩
def countRegion (k : Public) : Region := ⟨k.state, 8⟩
def lengthRegion (k : Public) : Region := ⟨k.length, 8⟩
def sourceRegion (k : Public) : Region := ⟨k.src, k.extent⟩
def stackRegion (p : Profile) (k : Public) : Region := ⟨k.sp, p.stack⟩
def codeRegion (p : Profile) (k : Public) : Region := ⟨k.entry, imageLength p⟩
def dst (k : Public) : Address := atOffset k.state (8 + k.used)
def destination (k : Public) : Region := ⟨dst k, k.count⟩

def readLoans (p : Profile) (k : Public) : List Region :=
  [sourceRegion k, lengthRegion k, stackRegion p k, codeRegion p k]

structure Geometry (p : Profile) (k : Public) : Prop where
  validState : (stateRegion k).Valid
  validReads : ∀ r ∈ readLoans p k, r.Valid
  stateAligned : k.state.toNat % 8 = 0
  lengthAligned : k.length.toNat % 8 = 0
  sourceExtent : k.count ≤ k.extent
  separate : ∀ r ∈ readLoans p k, (stateRegion k).Disjoint r
  resume : ¬ (codeRegion p k).Contains k.resume

structure Borrowed (p : Profile) (k : Public) (outside : List (Region × Bool)) : Prop where
  write : ∀ r ∈ outside, AllowsConcurrent (stateRegion k) r.1 true r.2
  read : ∀ r ∈ outside, ∀ a ∈ readLoans p k, AllowsConcurrent a r.1 false r.2

structure Access where
  pc : Address
  width : Nat
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none
  deriving DecidableEq

def Within (r : Region) (a : Address) (w : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size

def Safe (p : Profile) (k : Public) (e : Access) : Prop :=
  0 < e.width ∧ Within (codeRegion p k) e.pc e.width ∧
    (∀ a w, e.read = some (a,w) →
      Within (countRegion k) a w ∨ Within (lengthRegion k) a w ∨
        Within (sourceRegion k) a w ∨ Within (stackRegion p k) a w) ∧
    (∀ a w, e.write = some (a,w) → fits k.used k.count ∧ Within (stateRegion k) a w ∧
      (Within (countRegion k) a w ∨ Within (destination k) a w))

def workBound (p : Profile) (count : Nat) : Nat :=
  match p with
  | .linuxArm | .macosArm | .windowsArm => 14 + 4 * count
  | .linuxX86 | .macosX86 | .windowsX86 => 14 + 6 * count
  | .linuxRV => 14 + 6 * count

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
  admitsBorrows : Public → List (Region × Bool) → Prop := Borrowed p
  permitsAccess : Public → Access → Prop := Safe p
  stepsBound : Nat → Nat := workBound p

def Across {p : Profile} (m : Model p) (Q : Load p → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → Q l s es t

def Pair {p : Profile} (m : Model p) (Q : List Access → List Access → Prop) : Prop :=
  ∀ l l' s s' es es' t t', m.entry l s → m.entry l' s' →
    m.run l s es t → m.run l' s' es' t' → m.key l s = m.key l' s' → Q es es'

def snapshot (read : Address → Byte) (base : Address) (count : Nat) : List UInt8 :=
  (List.range count).map fun i => UInt8.ofBitVec (read (atOffset base i))

def result {p : Profile} (m : Model p) (k : Public) (s : m.State) : Nat × Nat × List UInt8 :=
  reference k.used k.count (snapshot (m.byte s) (atOffset k.state 8) capacity)
    (snapshot (m.byte s) k.src k.count)

def StatusAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.status t = BitVec.ofNat 64 (result m k s).1

def OutputAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  let out := result m k s
  m.word t k.state = BitVec.ofNat 64 out.2.1 ∧
  snapshot (m.byte t) (atOffset k.state 8) capacity = out.2.2

def Frame {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.frame s t ∧ ∀ a, ¬ (countRegion k).Contains a → ¬ (destination k).Contains a →
    m.byte t a = m.byte s a

def Rollback {p : Profile} (m : Model p) (s t : m.State) : Prop :=
  m.status t ≠ 0 → ∀ a, m.byte t a = m.byte s a

def Disclosure {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  StatusAgrees m k s t ∧ OutputAgrees m k s t ∧ Frame m k s t

def requirements {p : Profile} (m : Model p) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Across m fun l s _ t => StatusAgrees m (m.key l s) s t
    capacity := Across m fun l s _ t =>
      let k := m.key l s
      fits k.used k.count → m.status t = 0
    output := StoredAgrees ∧ Across m fun l s _ t => OutputAgrees m (m.key l s) s t
    independence := Across m fun l s _ t =>
      let k := m.key l s
      fits k.used k.count → ∀ i < k.count, m.byte t (atOffset (dst k) i) = m.byte s (atOffset k.src i)
    rollback := Across m fun _ s _ t => Rollback m s t
    commits := Across m fun l s _ t => Disclosure m (m.key l s) s t ∧ Rollback m s t
    footprint := Across m fun l s es t =>
      m.admitsBorrows (m.key l s) (m.outside s) ∧ Frame m (m.key l s) s t ∧
        ∀ e ∈ es, m.permitsAccess (m.key l s) e
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun l s es _ => es.length ≤ m.stepsBound (m.key l s).count
    trace := Pair m Eq
    disclosure := Across m fun l s _ t => Disclosure m (m.key l s) s t
    timing := ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum
    interaction := Across m fun l _ es _ => ∀ e ∈ es, m.ordinary l.actualEntry e }

end Quic.TlsAppend
