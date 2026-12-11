import Expected.QuicPut24Contract
import Expected.QuicRangeInsertX86Call

namespace Quic.RangeInsert.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def linkedEntry : OS → Val
  | .linux => 0x240100
  | .windows => 0x14001bb40
  | .macos => 0x100011850

def callerSuffix : List UInt8 :=
  [0x48, 0x8b, 0x74, 0x24, 0x10, 0xeb, 0x05, 0x48,
   0x8b, 0x74, 0x24, 0x08, 0x48, 0x89, 0x74, 0x24,
   0x10, 0x4c, 0x89, 0x6c, 0x24, 0x18, 0x4c, 0x89,
   0xe7, 0x48, 0x8d, 0x74, 0x24, 0x10, 0x48, 0x8d,
   0x54, 0x24, 0x18, 0xe8, 0x18, 0x00, 0x00, 0x00,
   0x31, 0xc0, 0xeb, 0x05]

def continuation {os : OS} (load : Load os.profile) : Val := load.actualCall + 5

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Prop where
  core : CallEntry load.actualEntry s
  linked : load.linkedEntry = linkedEntry os
  displacement : load.displacement = 29
  codeExtent : (Region.mk load.actualEntry 106).Valid
  callerExtent : (Region.mk (load.actualCall - 35) callerSuffix.length).Valid
  callerBytes : ∀ i (h : i < callerSuffix.length),
    s.mem.read (load.actualCall - 35 + BitVec.ofNat 64 i) = callerSuffix[i].toBitVec
  returnedPC : returnAddress s = continuation (os := os) load
  extent : (Region.mk s.regs.rdi spaceSize).Valid
  indexExtent : (Region.mk s.regs.rsi 8).Valid
  pnExtent : (Region.mk s.regs.rdx 8).Valid
  indexLease : (Region.mk s.regs.rdi spaceSize).Disjoint ⟨s.regs.rsi, 8⟩
  pnLease : (Region.mk s.regs.rdi spaceSize).Disjoint ⟨s.regs.rdx, 8⟩
  codeLease : (Region.mk s.regs.rdi spaceSize).Disjoint ⟨load.actualEntry, 106⟩
  callerLease : (Region.mk s.regs.rdi spaceSize).Disjoint
    ⟨load.actualCall - 35, callerSuffix.length⟩
  stateAlign : s.regs.rdi.toNat % 8 = 0
  indexAlign : s.regs.rsi.toNat % 8 = 0
  pnAlign : s.regs.rdx.toNat % 8 = 0
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  stackLease : (Region.mk s.regs.rdi spaceSize).Disjoint ⟨s.regs.rsp, 8⟩

structure Public where
  base : Val
  space : Val
  indexPtr : Val
  pnPtr : Val
  sp : Val
  ret : Val
  count : Val
  index : Val

def publicKey {os : OS} (load : Load os.profile) (s : Cpu) : Public :=
  ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, continuation (os := os) load,
   count s, index s⟩

def countNat (s : Cpu) := (count s).toNat
def indexNat (s : Cpu) := (index s).toNat
def packetValue (s : Cpu) := UInt64.ofBitVec (packet s)
def address (s : Cpu) := s.regs.rdi.toNat

abbrev Runs (os : OS) (load : Load os.profile) (s t : Cpu) : Prop :=
  Traced load.actualEntry (callTrace load.actualEntry s) s t

def Executions (os : OS) (P : Load os.profile → Cpu → Cpu → Prop) : Prop :=
  ∀ load s t, LoadedEntry os load s → Runs os load s t → P load s t

def Refines (os : OS) : Prop :=
  Executions os fun _ s t =>
    bytes t.mem = memoryAfter (bytes s.mem) (address s) (countNat s) (indexNat s) (packetValue s)

def Rollback (os : OS) : Prop :=
  Executions os fun _ s t => t.regs.rax ≠ 0 → bytes t.mem = bytes s.mem

def Frame (os : OS) : Prop :=
  Executions os fun _ s t => ∀ a,
    (Changed (address s) (countNat s) (indexNat s) a → address s ≤ a ∧ a < address s + spaceSize) ∧
    (¬ Changed (address s) (countNat s) (indexNat s) a → bytes t.mem a = bytes s.mem a)

def writtenByte (s : Cpu) (a : Nat) : UInt8 :=
  if a < address s + countOffset + 8 then
    UInt8.ofNat ((nextCount (countNat s) (indexNat s)) / 256 ^ (a - (address s + countOffset)))
  else if a < slotAddress (address s) (indexNat s + 1) then
    UInt8.ofNat ((packetValue s).toNat / 256 ^ ((a - slotAddress (address s) (indexNat s)) % 8))
  else bytes s.mem (a - 16)

def withinWord (r : Region) (a : Val) : Prop :=
  ∀ k, k < 8 → r.Contains (a + BitVec.ofNat 64 k)

def permitted (s : Cpu) (e : Event) : Prop :=
  match e.data with
  | none => True
  | some (.read ptr) =>
    withinWord ⟨s.regs.rdi, spaceSize⟩ ptr ∨ withinWord ⟨s.regs.rsi, 8⟩ ptr ∨ withinWord ⟨s.regs.rdx, 8⟩ ptr ∨ withinWord ⟨s.regs.rsp, 8⟩ ptr
  | some (.write ptr) => withinWord ⟨s.regs.rdi, spaceSize⟩ ptr

def DataBounds (os : OS) : Prop :=
  Executions os fun load s _ => ∀ e ∈ callTrace load.actualEntry s, permitted s e

def PublicTrace (os : OS) : Prop :=
  ∀ (load other : Load os.profile) s u, LoadedEntry os load s → LoadedEntry os other u →
    publicKey (os := os) load s = publicKey (os := os) other u →
    callTrace load.actualEntry s = callTrace other.actualEntry u

def duration (charge : Nat) (cost : Event → Nat) (trace : List Event) : Nat :=
  trace.length * charge + (trace.map cost).sum

def PublicTime (os : OS) : Prop :=
  ∀ (load other : Load os.profile) s u, LoadedEntry os load s → LoadedEntry os other u →
    publicKey (os := os) load s = publicKey (os := os) other u → ∀ charge cost,
    duration charge cost (callTrace load.actualEntry s) =
      duration charge cost (callTrace other.actualEntry u)

def ordinary (base : Val) : List Val :=
  offsets.map (addr base)

def actions (base : Val) (trace : List Event) : List ExternalAction :=
  trace.filterMap (fun e => if e.pc ∈ ordinary base then none else some .os)

def Internal (os : OS) : Prop :=
  Executions os fun load s _ => actions load.actualEntry (callTrace load.actualEntry s) = []

def Bounded (os : OS) : Prop :=
  (∀ (load : Load os.profile) s, LoadedEntry os load s → ∃ t, Runs os load s t) ∧
    Executions os fun load s _ => (callTrace load.actualEntry s).length ≤ 144

def requirements (os : OS) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := image
    loading := LoadPreserved os.profile
    status := Executions os fun _ s t => t.regs.rax = (status (countNat s) (indexNat s)).toBitVec
    capacity := Executions os fun _ s t => t.regs.rax = if (countNat s ≤ 12 ∧ indexNat s ≤ countNat s) then 0 else 2
    output := Refines os
    independence := Executions os fun _ s t => ∀ a,
      Changed (address s) (countNat s) (indexNat s) a → bytes t.mem a = writtenByte s a
    rollback := Rollback os
    commits := Rollback os ∧ Refines os
    footprint := Frame os ∧ DataBounds os
    abi := Executions os fun load s t =>
      t.rip = continuation (os := os) load ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r)
    execution := Bounded os
    trace := PublicTrace os
    disclosure := Refines os ∧ Frame os
    timing := PublicTime os
    interaction := Internal os }

def LinuxExpected : Prop := Equal (requirements .linux)
def WindowsExpected : Prop := Equal (requirements .windows)
def MacosExpected : Prop := Equal (requirements .macos)

end Quic.RangeInsert.X86_64
