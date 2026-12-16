import Expected.QuicPut24Contract
import Expected.QuicRangeInsertARM64Bytes

namespace Quic.RangeInsert.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def linkedEntry : OS → Word
  | .linux => 0x251f60
  | .windows => 0x14001c460
  | .macos => 0x100012e80

def callerSuffix : List UInt8 :=
  [0xed, 0x03, 0x19, 0xaa, 0x02, 0x00, 0x00, 0x14, 0xed, 0x03,
   0x18, 0xaa, 0xed, 0x33, 0x00, 0xf9, 0xf6, 0x37, 0x00, 0xf9,
   0xe0, 0x03, 0x15, 0xaa, 0xe1, 0x83, 0x01, 0x91, 0xe2, 0xa3,
   0x01, 0x91, 0x11, 0x00, 0x00, 0x94, 0x5f, 0x03, 0x00, 0xf9,
   0x03, 0x00, 0x00, 0x14]

def continuation {os : OS} (load : Load os.profile) : Word := load.actualCall + 4

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : CallEntry load.actualEntry s
  linked : load.linkedEntry = linkedEntry os
  displacement : load.displacement = 68
  codeExtent : (Region.mk load.actualEntry 128).Valid
  callerExtent : (Region.mk (load.actualCall - 32) callerSuffix.length).Valid
  callerBytes : ∀ i (h : i < callerSuffix.length),
    s.mem.read8 (load.actualCall - 32 + BitVec.ofNat 64 i) = callerSuffix[i].toBitVec
  returnReg : w s 30 = continuation (os := os) load
  extent : (Region.mk (w s 0) spaceSize).Valid
  indexExtent : (Region.mk (w s 1) 8).Valid
  pnExtent : (Region.mk (w s 2) 8).Valid
  indexLease : (Region.mk (w s 0) spaceSize).Disjoint ⟨w s 1, 8⟩
  pnLease : (Region.mk (w s 0) spaceSize).Disjoint ⟨w s 2, 8⟩
  codeLease : (Region.mk (w s 0) spaceSize).Disjoint ⟨load.actualEntry, 128⟩
  callerLease : (Region.mk (w s 0) spaceSize).Disjoint
    ⟨load.actualCall - 32, callerSuffix.length⟩
  stateAlign : (w s 0).toNat % 8 = 0
  indexAlign : (w s 1).toNat % 8 = 0
  pnAlign : (w s 2).toNat % 8 = 0
  stackAlign : s.sp.toNat % 16 = 0

structure Public where
  base : Word
  space : Word
  indexPtr : Word
  pnPtr : Word
  sp : Word
  ret : Word
  count : Word
  index : Word

def publicKey {os : OS} (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, w s 0, w s 1, w s 2, s.sp, continuation (os := os) load,
   entryCount s, entryIndex s⟩

def countNat (s : State) := (entryCount s).toNat
def indexNat (s : State) := (entryIndex s).toNat
def packet (s : State) := UInt64.ofBitVec (entryPN s)
def address (s : State) := (w s 0).toNat

abbrev Runs (os : OS) (load : Load os.profile) (s t : State) : Prop :=
  Traced load.actualEntry (callTrace load.actualEntry s) s t

def Executions (os : OS) (P : Load os.profile → State → State → Prop) : Prop :=
  ∀ load s t, LoadedEntry os load s → Runs os load s t → P load s t

def Refines (os : OS) : Prop :=
  Executions os fun _ s t =>
    bytes t.mem = memoryAfter (bytes s.mem) (address s) (countNat s) (indexNat s) (packet s)

def Rollback (os : OS) : Prop :=
  Executions os fun _ s t => w t 0 ≠ 0 → bytes t.mem = bytes s.mem

def Frame (os : OS) : Prop :=
  Executions os fun _ s t => ∀ a,
    (Changed (address s) (countNat s) (indexNat s) a → address s ≤ a ∧ a < address s + spaceSize) ∧
    (¬ Changed (address s) (countNat s) (indexNat s) a → bytes t.mem a = bytes s.mem a)

def writtenByte (s : State) (a : Nat) : UInt8 :=
  if a < address s + countOffset + 8 then
    UInt8.ofNat ((nextCount (countNat s) (indexNat s)) / 256 ^ (a - (address s + countOffset)))
  else if a < slotAddress (address s) (indexNat s + 1) then
    UInt8.ofNat ((packet s).toNat / 256 ^ ((a - slotAddress (address s) (indexNat s)) % 8))
  else bytes s.mem (a - 16)

def withinWord (r : Region) (a : Word) : Prop :=
  ∀ k, k < 8 → r.Contains (a + BitVec.ofNat 64 k)

def permitted (s : State) (e : Event) : Prop :=
  match e.data with
  | none => True
  | some (.read ptr) =>
    withinWord ⟨w s 0, spaceSize⟩ ptr ∨ withinWord ⟨w s 1, 8⟩ ptr ∨ withinWord ⟨w s 2, 8⟩ ptr
  | some (.write ptr) => withinWord ⟨w s 0, spaceSize⟩ ptr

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

def ordinary (base : Word) : List Word :=
  (List.range 32).map (fun n => base + BitVec.ofNat 64 (n * 4))

def actions (base : Word) (trace : List Event) : List ExternalAction :=
  trace.filterMap (fun e => if e.pc ∈ ordinary base then none else some .os)

def Internal (os : OS) : Prop :=
  Executions os fun load s _ => actions load.actualEntry (callTrace load.actualEntry s) = []

def Bounded (os : OS) : Prop :=
  (∀ (load : Load os.profile) s, LoadedEntry os load s → ∃ t, Runs os load s t) ∧
    Executions os fun load s _ => (callTrace load.actualEntry s).length ≤ 122

def requirements (os : OS) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec
    loading := LoadPreserved os.profile
    status := Executions os fun _ s t => w t 0 = (status (countNat s) (indexNat s)).toBitVec
    capacity := Executions os fun _ s t => w t 0 = if entryValid s then 0 else 2
    output := Refines os
    independence := Executions os fun _ s t => ∀ a,
      Changed (address s) (countNat s) (indexNat s) a → bytes t.mem a = writtenByte s a
    rollback := Rollback os
    commits := Rollback os ∧ Refines os
    footprint := Frame os ∧ DataBounds os
    abi := Executions os fun load s t =>
      t.pc = continuation (os := os) load ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 9 ≤ r.toNat → t.regs.read r = s.regs.read r)
    execution := Bounded os
    trace := PublicTrace os
    disclosure := Refines os ∧ Frame os
    timing := PublicTime os
    interaction := Internal os }

def LinuxExpected : Prop := Equal (requirements .linux)
def WindowsExpected : Prop := Equal (requirements .windows)
def MacosExpected : Prop := Equal (requirements .macos)

end Quic.RangeInsert.ARM64
