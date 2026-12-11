import Models.QuicAddRefARM64
import Reference.QuicAddRef
import Expected.QuicPut24Contract

namespace Quic.AddRef.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract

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
  inputExtent : (Region.mk (input s) refSize).Valid
  codeExtent : (Region.mk base 44).Valid
  packetAlignment : (packet s).toNat % 8 = 0
  inputAlignment : (input s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  packetInput : (Region.mk (packet s) packetSize).Disjoint ⟨input s, refSize⟩
  packetCode : (Region.mk (packet s) packetSize).Disjoint ⟨base, 44⟩

def Run (base : Word) (s t : State) : Prop := Retired (program base) 11 s t

def All (P : Word → State → State → Prop) : Prop :=
  ∀ base s t, Entry base s → Run base s t → P base s t

def frameRef (s : State) : FrameRef :=
  ⟨(lo s).extractLsb' 0 8, (lo s).extractLsb' 8 8, (lo s).extractLsb' 16 16,
    (lo s).extractLsb' 32 32, hi s⟩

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
  fits ⟨base, 44⟩ e.1 4 ∧
  (∀ a w, e.2.1 = some (a,w) → fits ⟨packet s, packetSize⟩ a w ∨ fits ⟨input s, refSize⟩ a w) ∧
  (∀ a w, e.2.2 = some (a,w) → fits ⟨packet s, packetSize⟩ a w)

def output : Prop := All fun _ s t => referenceBytes s t
def frame : Prop := All fun _ s t => exactFrame s t
def status : Prop := All fun _ _ t => reg t 0 = 0
def returned : Prop := All fun _ s t =>
  t.pc = reg s 30 ∧ ambient t = ambient s ∧
  ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → reg t i = reg s i
def execution : Prop := ∀ base s, Entry base s → ∃ t, Run base s t
def footprint : Prop := All fun base s t =>
  trace base s = publicTrace base s ∧ exactFrame s t ∧
  ∀ e ∈ trace base s, FitsTrace base s e

def PublicEq (s t : State) : Prop :=
  packet s = packet t ∧ input s = input t ∧ used s = used t ∧ reg s 30 = reg t 30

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

end Quic.AddRef.ARM64
