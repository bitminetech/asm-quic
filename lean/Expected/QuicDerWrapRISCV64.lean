import Models.RISCV64WordRAM
import Expected.QuicDerWrapBaseline

noncomputable section
namespace Quic.DerWrap.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline

def fetchBytes : List (BitVec 8) :=
  [0x9c, 0x69, 0x3e, 0x95, 0x9c, 0x6d, 0x3e, 0x96, 0x98, 0x65, 0x83, 0xc7, 0x05, 0x00, 0x32, 0x88,
   0x23, 0x00, 0xf6, 0x00, 0x05, 0x06, 0x93, 0x08, 0x00, 0x08, 0x63, 0x65, 0x17, 0x03, 0x93, 0x08,
   0x00, 0x10, 0x63, 0x6c, 0x17, 0x01, 0x93, 0x07, 0x20, 0x08, 0x23, 0x00, 0xf6, 0x00, 0x93, 0x57,
   0x87, 0x00, 0xa3, 0x00, 0xf6, 0x00, 0x09, 0x06, 0x31, 0xa0, 0x93, 0x07, 0x10, 0x08, 0x23, 0x00,
   0xf6, 0x00, 0x05, 0x06, 0x23, 0x00, 0xe6, 0x00, 0x05, 0x06, 0x33, 0x08, 0x06, 0x41, 0x3a, 0x98,
   0x23, 0xb0, 0x06, 0x01, 0x09, 0xcb, 0x83, 0x47, 0x05, 0x00, 0x23, 0x00, 0xf6, 0x00, 0x05, 0x05,
   0x05, 0x06, 0x7d, 0x17, 0x6d, 0xfb, 0x01, 0x45, 0x82, 0x80, 0x13, 0x00]

def bodyLength : Nat := 106

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 2, 4, 6, 8, 10, 14, 16, 20, 22, 26, 30, 34, 38, 42, 46, 50, 54, 56, 58, 62, 66, 68, 72, 74, 78, 80, 84, 86, 90, 94, 96, 98, 100, 102, 104]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

/-- The generated Sail expansions of the compressed forms reached in this leaf. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_MV (src, dst) => execute_C_MV src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_J offset => execute_C_J offset
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (16, r 11, r 15, false, 8))
  | 2 => some (2, .RTYPE (r 15, r 10, r 10, .ADD))
  | 4 => some (2, .LOAD (24, r 11, r 15, false, 8))
  | 6 => some (2, .RTYPE (r 15, r 12, r 12, .ADD))
  | 8 => some (2, .LOAD (8, r 11, r 14, false, 8))
  | 10 => some (4, .LOAD (0, r 11, r 15, true, 1))
  | 14 => some (2, .RTYPE (r 12, r 0, r 16, .ADD))
  | 16 => some (4, .STORE (0, r 15, r 12, 1))
  | 20 => some (2, .ITYPE (1, r 12, r 12, .ADDI))
  | 22 => some (4, .ITYPE (128, r 0, r 17, .ADDI))
  | 26 => some (4, .BTYPE (42, r 17, r 14, .BLTU))
  | 30 => some (4, .ITYPE (256, r 0, r 17, .ADDI))
  | 34 => some (4, .BTYPE (24, r 17, r 14, .BLTU))
  | 38 => some (4, .ITYPE (130, r 0, r 15, .ADDI))
  | 42 => some (4, .STORE (0, r 15, r 12, 1))
  | 46 => some (4, .SHIFTIOP (8, r 14, r 15, .SRLI))
  | 50 => some (4, .STORE (1, r 15, r 12, 1))
  | 54 => some (2, .ITYPE (2, r 12, r 12, .ADDI))
  | 56 => some (2, .JAL (12, r 0))
  | 58 => some (4, .ITYPE (129, r 0, r 15, .ADDI))
  | 62 => some (4, .STORE (0, r 15, r 12, 1))
  | 66 => some (2, .ITYPE (1, r 12, r 12, .ADDI))
  | 68 => some (4, .STORE (0, r 14, r 12, 1))
  | 72 => some (2, .ITYPE (1, r 12, r 12, .ADDI))
  | 74 => some (4, .RTYPE (r 16, r 12, r 16, .SUB))
  | 78 => some (2, .RTYPE (r 14, r 16, r 16, .ADD))
  | 80 => some (4, .STORE (0, r 16, r 13, 8))
  | 84 => some (2, .BTYPE (18, r 0, r 14, .BEQ))
  | 86 => some (4, .LOAD (0, r 10, r 15, true, 1))
  | 90 => some (4, .STORE (0, r 15, r 12, 1))
  | 94 => some (2, .ITYPE (1, r 10, r 10, .ADDI))
  | 96 => some (2, .ITYPE (1, r 12, r 12, .ADDI))
  | 98 => some (2, .ITYPE (-1, r 14, r 14, .ADDI))
  | 100 => some (2, .BTYPE (-14, r 0, r 14, .BNE))
  | 102 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 104 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

def ImagePartitionExpected : Prop :=
  ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = sites ++ [bodyLength]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (offset : Nat), offset ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    (decodeAt offset).run m = .ok (expandedAt offset).get! m

/-- Aligned targets fetch a word. A compressed instruction at offset 2
within a word needs only its own halfword. The linked entry is word-aligned. -/
def FetchExtentExpected : Prop :=
  ∀ offset ∈ sites,
    let width := if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2
    offset % 2 = 0 ∧ offset + width ≤ fetchBytes.length

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | .F_Base word => return some (4, expand (← encdec_backwards word))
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
    s.sourceExtent, s.destinationExtent, (word (atOffset args 16)).toNat,
    (word (atOffset args 24)).toNat, (word (atOffset args 8)).toNat⟩

def ReadScope (k : Public) (a : Word) (width : Nat) : Prop :=
  (width = 8 ∧ ∃ i ∈ [8, 16, 24], a = atOffset k.args i) ∨
  (width = 1 ∧ (a = k.args ∨ (inputRegion k).Contains a))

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
  tagValid : PermittedTag (UInt8.ofBitVec (liveByte s s.machine (key l s).args))
  code : ∀ i < fetchBytes.length,
    liveByte s s.machine (atOffset l.actualEntry i) = fetchBytes[i]! ∧
    s.footprint (s.physicalAt (atOffset l.actualEntry i)).toNat
  fetchGrant : ∀ m, ProtectedFrame s.footprint s.machine m → ∀ i ∈ sites,
    InitialFetchGranules (view s m) m (atOffset l.actualEntry i) (halfword i) (halfword (i+2))
  readGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ a w, ReadScope (key l s) a w →
      OrdinaryRead (view s m) m a w (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  sourceProtected : ∀ a, (inputRegion (key l s)).Contains a →
    s.footprint (s.physicalAt a).toNat
  argsProtected : ∀ a, (argsRegion (key l s)).Contains a →
    s.footprint (s.physicalAt a).toNat
  wordGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    OrdinaryWordWrite m (key l s).written (s.physicalAt (key l s).written)
  byteGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ i < size (key l s), let a := atOffset (output (key l s)) i;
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

end Quic.DerWrap.RISCV64
