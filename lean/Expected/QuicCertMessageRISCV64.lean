import Models.RISCV64WordRAM
import Expected.QuicCertMessageBaseline

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline

def fetchBytes : List (BitVec 8) :=
  [0x03, 0xb7, 0x05, 0x00, 0x63, 0x06, 0x07, 0x0a, 0x93, 0x07, 0x00, 0x20, 0x63, 0xe2, 0xe7, 0x0a,
   0x83, 0xb7, 0x85, 0x00, 0x63, 0xee, 0xe7, 0x08, 0x83, 0xb7, 0x05, 0x01, 0x03, 0xb8, 0x85, 0x01,
   0x63, 0x68, 0xf8, 0x08, 0x33, 0x08, 0xf8, 0x40, 0x93, 0x08, 0xd7, 0x00, 0x63, 0x6e, 0x18, 0x07,
   0x33, 0x06, 0xf6, 0x00, 0x93, 0x07, 0xb0, 0x00, 0x23, 0x00, 0xf6, 0x00, 0xa3, 0x00, 0x06, 0x00,
   0x93, 0x07, 0x97, 0x00, 0xa3, 0x01, 0xf6, 0x00, 0x93, 0xd7, 0x87, 0x00, 0x23, 0x01, 0xf6, 0x00,
   0x23, 0x02, 0x06, 0x00, 0xa3, 0x02, 0x06, 0x00, 0x93, 0x07, 0x57, 0x00, 0xa3, 0x03, 0xf6, 0x00,
   0x93, 0xd7, 0x87, 0x00, 0x23, 0x03, 0xf6, 0x00, 0x23, 0x04, 0x06, 0x00, 0x23, 0x05, 0xe6, 0x00,
   0x93, 0x57, 0x87, 0x00, 0xa3, 0x04, 0xf6, 0x00, 0x13, 0x06, 0xb6, 0x00, 0x83, 0x47, 0x05, 0x00,
   0x23, 0x00, 0xf6, 0x00, 0x13, 0x05, 0x15, 0x00, 0x13, 0x06, 0x16, 0x00, 0x13, 0x07, 0xf7, 0xff,
   0xe3, 0x16, 0x07, 0xfe, 0x23, 0x00, 0x06, 0x00, 0xa3, 0x00, 0x06, 0x00, 0x23, 0xb0, 0x16, 0x01,
   0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00, 0x13, 0x05, 0x10, 0x00, 0x67, 0x80, 0x00, 0x00,
   0x13, 0x05, 0x20, 0x00, 0x67, 0x80, 0x00, 0x00]

def bodyLength : Nat := 184

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := List.range 46 |>.map (4 * ·)

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .LOAD (0, r 11, r 14, false, 8))
  | 4 => some (4, .BTYPE (172, r 0, r 14, .BEQ))
  | 8 => some (4, .ITYPE (512, r 0, r 15, .ADDI))
  | 12 => some (4, .BTYPE (164, r 14, r 15, .BLTU))
  | 16 => some (4, .LOAD (8, r 11, r 15, false, 8))
  | 20 => some (4, .BTYPE (156, r 14, r 15, .BLTU))
  | 24 => some (4, .LOAD (16, r 11, r 15, false, 8))
  | 28 => some (4, .LOAD (24, r 11, r 16, false, 8))
  | 32 => some (4, .BTYPE (144, r 15, r 16, .BLTU))
  | 36 => some (4, .RTYPE (r 15, r 16, r 16, .SUB))
  | 40 => some (4, .ITYPE (13, r 14, r 17, .ADDI))
  | 44 => some (4, .BTYPE (124, r 17, r 16, .BLTU))
  | 48 => some (4, .RTYPE (r 15, r 12, r 12, .ADD))
  | 52 => some (4, .ITYPE (11, r 0, r 15, .ADDI))
  | 56 => some (4, .STORE (0, r 15, r 12, 1))
  | 60 => some (4, .STORE (1, r 0, r 12, 1))
  | 64 => some (4, .ITYPE (9, r 14, r 15, .ADDI))
  | 68 => some (4, .STORE (3, r 15, r 12, 1))
  | 72 => some (4, .SHIFTIOP (8, r 15, r 15, .SRLI))
  | 76 => some (4, .STORE (2, r 15, r 12, 1))
  | 80 => some (4, .STORE (4, r 0, r 12, 1))
  | 84 => some (4, .STORE (5, r 0, r 12, 1))
  | 88 => some (4, .ITYPE (5, r 14, r 15, .ADDI))
  | 92 => some (4, .STORE (7, r 15, r 12, 1))
  | 96 => some (4, .SHIFTIOP (8, r 15, r 15, .SRLI))
  | 100 => some (4, .STORE (6, r 15, r 12, 1))
  | 104 => some (4, .STORE (8, r 0, r 12, 1))
  | 108 => some (4, .STORE (10, r 14, r 12, 1))
  | 112 => some (4, .SHIFTIOP (8, r 14, r 15, .SRLI))
  | 116 => some (4, .STORE (9, r 15, r 12, 1))
  | 120 => some (4, .ITYPE (11, r 12, r 12, .ADDI))
  | 124 => some (4, .LOAD (0, r 10, r 15, true, 1))
  | 128 => some (4, .STORE (0, r 15, r 12, 1))
  | 132 => some (4, .ITYPE (1, r 10, r 10, .ADDI))
  | 136 => some (4, .ITYPE (1, r 12, r 12, .ADDI))
  | 140 => some (4, .ITYPE ((-1), r 14, r 14, .ADDI))
  | 144 => some (4, .BTYPE (-20, r 0, r 14, .BNE))
  | 148 => some (4, .STORE (0, r 0, r 12, 1))
  | 152 => some (4, .STORE (1, r 0, r 12, 1))
  | 156 => some (4, .STORE (0, r 17, r 13, 8))
  | 160 => some (4, .ITYPE (0, r 0, r 10, .ADDI))
  | 164 => some (4, .JALR (0, r 1, r 0))
  | 168 => some (4, .ITYPE (1, r 0, r 10, .ADDI))
  | 172 => some (4, .JALR (0, r 1, r 0))
  | 176 => some (4, .ITYPE (2, r 0, r 10, .ADDI))
  | 180 => some (4, .JALR (0, r 1, r 0))
  | _ => none

def wordAt (offset : Nat) : BitVec 32 := halfword (offset + 2) ++ halfword offset

def ImagePartitionExpected : Prop :=
  ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = sites ++ [bodyLength]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (offset : Nat), offset ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    (encdec_backwards (wordAt offset)).run m = .ok (expandedAt offset).get!.2 m

def FetchExtentExpected : Prop :=
  ∀ offset ∈ sites, offset % 4 = 0 ∧ offset + 4 ≤ fetchBytes.length

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_Base word => return some (4, ← encdec_backwards word)
  | _ => return none

def FetchDecodeExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Word) (offset : Nat),
    offset ∈ sites →
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2)) →
    fetchDecode.run m = .ok (expandedAt offset) m

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (offset, rhs, lhs, op) => execute_BTYPE offset rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (offset, dst) => execute_JAL offset dst
  | .JALR (offset, src, dst) => execute_JALR offset src dst
  | _ => pure (.Illegal_Instruction ())

/-- Data observations are taken from the decoded instruction's register operands. -/
def observed (width : Nat) (inst : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  match inst with
  | .LOAD (imm, src, _, _, size) =>
    let ptr ← rX_bits src
    return ⟨pc, width, some (ptr + sign_extend (m := 64) imm, size), none⟩
  | .STORE (imm, _, dst, size) =>
    let ptr ← rX_bits dst
    return ⟨pc, width, none, some (ptr + sign_extend (m := 64) imm, size)⟩
  | _ => return ⟨pc, width, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← observed width inst
    if ← retireDecoded scalar width inst then return some event else return none
  | none => return none

inductive Executes : List Access → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes [] s s
  | next {events : List Access} {s t u : RAMMachine} {e : Access}
      (atPC : s.regs.get? .PC = some e.pc)
      (step : fetchedStep.run s = .ok (some e) t)
      (tail : Executes events t u) :
      Executes (e :: events) s u


open Quic.Put24.Contract (Load)
open Quic.RISCV64.WordRAM

structure Guest where
  machine : RAMMachine
  mapping : LinuxMapping
  physicalAt : Word → Word
  footprint : Nat → Prop
  sourceExtent : Nat
  destinationExtent : Nat
  outside : List (Region × Bool)

def liveByte (s : Guest) (m : RAMMachine) (a : Word) : Byte :=
  (m.mem[(s.physicalAt a).toNat]?).getD 0

def view (s : Guest) (m : RAMMachine) : LinuxMapping :=
  {s.mapping with byteAt := liveByte s m}

def read64 (s : Guest) (a : Word) : Word := mappedBytes (view s s.machine) a 8

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def key (l : Load .linuxRV) (s : Guest) : Public :=
  let r := reg s.machine
  let args := r .x11
  let word := read64 s
  ⟨l.actualEntry, continuation l, r .x10, args, r .x12, r .x13, r .x2,
    s.sourceExtent, s.destinationExtent, (word (atOffset args 16)).toNat, (word args).toNat⟩

def ReadScope (k : Public) (a : Word) (width : Nat) : Prop :=
  (width = 8 ∧ ∃ i ∈ [0, 8, 16, 24], a = atOffset k.args i) ∨
  (width = 1 ∧ (srcRegion k).Contains a)

def Writable (k : Public) (a : Word) : Prop :=
  (dstRegion k).Contains a ∨ (writtenRegion k).Contains a

/-- Platform grants are scoped to the entry guest's live RAM and may be
reused only while its protected physical footprint and controls agree. -/
structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  linkEntry : l.linkedEntry = linkedEntry .linuxRV
  linkCall : l.linkedCall ∈ linkedCalls .linuxRV
  pc : s.machine.regs.get? .PC = some l.actualEntry
  link : s.machine.regs.get? .x1 = some (continuation l)
  registers : ∀ r ∈ [.x2,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17],
    (s.machine.regs.get? r).isSome
  geometry : Geometry .linuxRV image.length (key l s)
  borrowed : Borrowed .linuxRV image.length (key l s) s.outside
  entryAligned : l.actualEntry.toNat % 4 = 0
  returnAligned : (continuation l).toNat % 2 = 0
  stackAligned : (reg s.machine .x2).toNat % 16 = 0
  returnExecutable : s.mapping.executable (continuation l)
  misa : s.machine.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.machine.regs.get? .senvcfg = some 0
  menvcfg : s.machine.regs.get? .menvcfg = some 0
  user : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ bits : Word, s.machine.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∀ m, ControlsAgree s.machine m →
    ∃ mode, (translationMode .User).run m = .ok mode m
  sourceExtentEq : read64 s (atOffset (key l s).args 8) = BitVec.ofNat 64 s.sourceExtent
  destinationExtentEq : read64 s (atOffset (key l s).args 24) =
    BitVec.ofNat 64 s.destinationExtent
  code : ∀ i < fetchBytes.length,
    liveByte s s.machine (atOffset l.actualEntry i) = fetchBytes[i]! ∧
    s.footprint (s.physicalAt (atOffset l.actualEntry i)).toNat
  fetchGrant : ∀ m, ProtectedFrame s.footprint s.machine m → ∀ i ∈ sites,
    InitialFetchGranules (view s m) m (atOffset l.actualEntry i) (halfword i) (halfword (i+2))
  readGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ a w, ReadScope (key l s) a w →
      OrdinaryRead (view s m) m a w (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  sourceProtected : ∀ a, (srcRegion (key l s)).Contains a →
    s.footprint (s.physicalAt a).toNat
  argsProtected : ∀ a, (argsRegion (key l s)).Contains a →
    s.footprint (s.physicalAt a).toNat
  wordGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    OrdinaryWordWrite m (key l s).written (s.physicalAt (key l s).written)
  byteGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ i < s.destinationExtent, let a := atOffset (key l s).dst i;
      OrdinaryByteWrite m a (s.physicalAt a)
  writtenContiguous : ∀ i < 8,
    s.physicalAt (atOffset (key l s).written i) = atOffset (s.physicalAt (key l s).written) i
  writeUnprotected : ∀ a, Writable (key l s) a → ¬ s.footprint (s.physicalAt a).toNat
  noSynonym : ∀ a, Writable (key l s) a → ∀ other,
    s.physicalAt a = s.physicalAt other → a = other

def frame (s t : Guest) : Prop :=
  ProtectedFrame s.footprint s.machine t.machine ∧
  {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine ∧
  {t with machine := s.machine} = s

def machine : Model .linuxRV where
  State := Guest
  image := image
  entry := Loaded
  key := key
  outside := Guest.outside
  run := fun l s es t => Executes es s.machine t.machine ∧
    t.machine.regs.get? .PC = some (continuation l) ∧
    (∀ e ∈ es, e.pc ≠ continuation l) ∧ {t with machine := s.machine} = s
  byte := fun s => liveByte s s.machine
  word := read64
  status := fun s => reg s.machine .x10
  abi := fun l s t => t.machine.regs.get? .PC = some (continuation l) ∧
    t.machine.regs.get? .nextPC = some (continuation l) ∧ frame s t
  frame := frame
  ordinary := fun base e => ∃ i ∈ sites, e.pc = atOffset base i ∧ e.width = (expandedAt i).get!.1

def LinuxExpected : Prop := Baseline.Equal (requirements machine)

end Quic.CertMessage.RISCV64
