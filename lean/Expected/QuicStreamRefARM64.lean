import Models.QuicStreamRefARM64
import Reference.QuicStreamRef
import Expected.QuicPut24Contract

namespace Quic.StreamRef.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Quic.AddRef

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  alive : s.status = .Running
  capacity : (used s).toNat < Quic.AddRef.capacity
  access : Access s
  packetExtent : (Region.mk (packet s) packetSize).Valid
  kindExtent : (Region.mk (kindPtr s) 8).Valid
  generationExtent : (Region.mk (generationPtr s) 4).Valid
  slotExtent : (Region.mk (slotPtr s) 8).Valid
  codeExtent : (Region.mk base 56).Valid
  packetAlignment : (packet s).toNat % 8 = 0
  kindAlignment : (kindPtr s).toNat % 8 = 0
  generationAlignment : (generationPtr s).toNat % 8 = 0
  slotAlignment : (slotPtr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  packetKind : (Region.mk (packet s) packetSize).Disjoint ⟨kindPtr s, 8⟩
  packetGeneration : (Region.mk (packet s) packetSize).Disjoint ⟨generationPtr s, 4⟩
  packetSlot : (Region.mk (packet s) packetSize).Disjoint ⟨slotPtr s, 8⟩
  packetCode : (Region.mk (packet s) packetSize).Disjoint ⟨base, 56⟩

def Run (base : Word) (s t : State) : Prop := Retired (program base) 14 s t

def All (P : Word → State → State → Prop) : Prop :=
  ∀ base s t, Entry base s → Run base s t → P base s t

def frameRef (s : State) : FrameRef := reference (kind s) (generation s) (slot s)

def referenceBytes (s t : State) : Prop :=
  ∀ i, i < packetSize → t.mem.read8 (packet s + BitVec.ofNat 64 i) =
    append (fun j => s.mem.read8 (packet s + BitVec.ofNat 64 j)) (used s).toNat (frameRef s) i

def ByteOutside (s : State) (p : Word) : Prop :=
  (∀ i, i < 8 → p ≠ targetSlot s + BitVec.ofNat 64 i) ∧
  (∀ i, i < 8 → p ≠ targetSlot s + 8 + BitVec.ofNat 64 i) ∧
  (∀ i, i < 8 → p ≠ packet s + 48 + BitVec.ofNat 64 i)

def exactFrame (s t : State) : Prop :=
  ∀ p, ByteOutside s p → t.mem.read8 p = s.mem.read8 p

def fits (region : Region) (a : Word) (width : Nat) : Prop :=
  region.base.toNat ≤ a.toNat ∧ a.toNat + width ≤ region.base.toNat + region.size

def FitsTrace (base : Word) (s : State) (e : Event) : Prop :=
  fits ⟨base, 56⟩ e.1 4 ∧
  (∀ a w, e.2.1 = some (a,w) → fits ⟨packet s, packetSize⟩ a w ∨
    fits ⟨kindPtr s, 8⟩ a w ∨ fits ⟨generationPtr s, 4⟩ a w ∨ fits ⟨slotPtr s, 8⟩ a w) ∧
  (∀ a w, e.2.2 = some (a,w) → fits ⟨packet s, packetSize⟩ a w)

def output : Prop := All fun _ s t => referenceBytes s t
def frame : Prop := All fun _ s t => exactFrame s t
def status : Prop := All fun _ _ t => reg t 0 = 0
def returned : Prop := All fun _ s t =>
  t.pc = reg s 30 ∧ ambient t = ambient s ∧
  ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → reg t i = reg s i
def execution : Prop := ∀ base s, Entry base s → ∃ t, Run base s t
def footprint : Prop := All fun base s t =>
  trace base s = publicTrace base s ∧ exactFrame s t ∧
  ∀ e ∈ trace base s, FitsTrace base s e

def PublicEq (s t : State) : Prop :=
  packet s = packet t ∧ kindPtr s = kindPtr t ∧ generationPtr s = generationPtr t ∧
  slotPtr s = slotPtr t ∧ used s = used t ∧ reg s 30 = reg t 30

def traceGuarantee : Prop := ∀ base s t, Entry base s → Entry base t →
  PublicEq s t → trace base s = trace base t

def rollback : Prop := All fun _ s t => reg t 0 ≠ 0 → t.mem = s.mem

def contract (os : OS) : Requirements := requirements
  { image := words.flatMap fun (w : BitVec 32) => (List.range 4).map fun i => UInt8.ofBitVec ((w >>> (8*i)).setWidth 8)
    loading := LoadPreserved os.profile
    status := status
    capacity := status
    output := output
    independence := output
    rollback := rollback
    commits := status ∧ output
    footprint := footprint
    abi := returned
    execution := execution
    trace := traceGuarantee
    disclosure := output ∧ frame
    timing := ∀ cost : Event → Nat, ∀ base s t, Entry base s → Entry base t → PublicEq s t →
      ((trace base s).map cost).sum = ((trace base t).map cost).sum
    interaction := footprint }

def LinuxExpected : Prop := Equal (contract .linux)
def WindowsExpected : Prop := Equal (contract .windows)
def MacosExpected : Prop := Equal (contract .macos)

end Quic.StreamRef.ARM64
