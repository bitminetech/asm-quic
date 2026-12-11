import Models.QuicAddRefX86_64
import Reference.QuicAddRef
import Expected.QuicPut24Contract

namespace Quic.AddRef.X86_64

open X86 Quic.Baseline Quic.Put24.Contract

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure Entry (base : Val) (s : Cpu) : Prop where
  image : memoryImage base s.mem = byteImage
  pc : s.rip = base
  alive : s.ms = none
  capacity : (used s).toNat < Quic.AddRef.capacity
  packetExtent : (Region.mk (packet s) packetSize).Valid
  inputExtent : (Region.mk (input s) refSize).Valid
  codeExtent : (Region.mk base 41).Valid
  packetAlignment : (packet s).toNat % 8 = 0
  inputAlignment : (input s).toNat % 8 = 0
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  packetStack : (Region.mk (packet s) packetSize).Disjoint ⟨s.regs.rsp, 8⟩
  canonicalLink : canonical (s.mem.readSize .q s.regs.rsp) = true
  packetInput : (Region.mk (packet s) packetSize).Disjoint ⟨input s, refSize⟩
  packetCode : (Region.mk (packet s) packetSize).Disjoint ⟨base, 41⟩

def Run (base : Val) (s t : Cpu) : Prop := runFetched base s 12 = some t

def All (P : Val → Cpu → Cpu → Prop) : Prop :=
  ∀ base s t, Entry base s → Run base s t → P base s t

def frameRef (s : Cpu) : FrameRef :=
  ⟨(lo s).extractLsb' 0 8, (lo s).extractLsb' 8 8, (lo s).extractLsb' 16 16,
    (lo s).extractLsb' 32 32, hi s⟩

def referenceBytes (s t : Cpu) : Prop :=
  ∀ i, i < packetSize → t.mem.read (packet s + BitVec.ofNat 64 i) =
    append (fun j => s.mem.read (packet s + BitVec.ofNat 64 j)) (used s).toNat (frameRef s) i

def ByteOutside (s : Cpu) (p : Val) : Prop :=
  (∀ i, i < 8 → p ≠ targetSlot s + BitVec.ofNat 64 i) ∧
  (∀ i, i < 8 → p ≠ targetSlot s + 8 + BitVec.ofNat 64 i) ∧
  (∀ i, i < 8 → p ≠ packet s + 48 + BitVec.ofNat 64 i)

def exactFrame (s t : Cpu) : Prop :=
  ∀ p, ByteOutside s p → t.mem.read p = s.mem.read p

def fits (region : Region) (a : Val) (width : Nat) : Prop :=
  region.base.toNat ≤ a.toNat ∧ a.toNat + width ≤ region.base.toNat + region.size

def FitsTrace (base : Val) (s : Cpu) (e : Event) : Prop :=
  (∃ n ∈ offsets, e.1 = base + BitVec.ofNat 64 n ∧ n < 41) ∧
  (∀ a w, e.2.1 = some (a,w) → fits ⟨packet s, packetSize⟩ a w ∨
    fits ⟨input s, refSize⟩ a w ∨ fits ⟨s.regs.rsp, 8⟩ a w) ∧
  (∀ a w, e.2.2 = some (a,w) → fits ⟨packet s, packetSize⟩ a w)

def output : Prop := All fun _ s t => referenceBytes s t
def frame : Prop := All fun _ s t => exactFrame s t
def status : Prop := All fun _ _ t => t.regs.rax = 0
def returned : Prop := All fun _ s t =>
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s
def execution : Prop := ∀ base s, Entry base s → ∃ t, Run base s t
def footprint : Prop := All fun base s t =>
  trace s = expectedTrace s ∧ exactFrame s t ∧
  ∀ e ∈ trace s, FitsTrace base s e

def PublicEq (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ packet s = packet t ∧ input s = input t ∧ used s = used t ∧ s.regs.rsp = t.regs.rsp

def traceGuarantee : Prop := ∀ base s t, Entry base s → Entry base t →
  PublicEq s t → trace s = trace t

def rollback : Prop := All fun _ s t => t.regs.rax ≠ 0 → t.mem = s.mem

def contract (os : OS) : Requirements := requirements
  { image := byteImage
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
      ((trace s).map cost).sum = ((trace t).map cost).sum
    interaction := footprint }

def LinuxExpected : Prop := Equal (contract .linux)
def WindowsExpected : Prop := Equal (contract .windows)
def MacosExpected : Prop := Equal (contract .macos)

end Quic.AddRef.X86_64
