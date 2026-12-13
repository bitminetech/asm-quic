import Models.RISCV64StableRAM
import Expected.QuicStreamReadContract

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

def fetchBytes : List (BitVec 8) :=
  [0x9c, 0x6a, 0x83, 0xb2, 0x86, 0x00, 0x63, 0xe9, 0xf2, 0x0a, 0xb3, 0x82,
   0xf2, 0x40, 0x03, 0x38, 0x86, 0x00, 0x63, 0xe3, 0x02, 0x0b, 0x63, 0x03,
   0x08, 0x0a, 0x3e, 0x97, 0x1c, 0x62, 0x94, 0x62, 0x83, 0x32, 0x05, 0x06,
   0x13, 0xd3, 0xe2, 0x03, 0x63, 0x16, 0x03, 0x08, 0x63, 0xe4, 0xf2, 0x08,
   0xb3, 0x82, 0xf2, 0x40, 0x63, 0xe0, 0x02, 0x09, 0x03, 0x33, 0x85, 0x05,
   0x63, 0xec, 0x67, 0x06, 0xb3, 0x87, 0x67, 0x40, 0xbe, 0x92, 0x63, 0xe7,
   0x56, 0x06, 0x41, 0x43, 0x63, 0xe4, 0x66, 0x06, 0xb3, 0x86, 0x66, 0x40,
   0x83, 0x38, 0x85, 0x04, 0x16, 0x85, 0x63, 0x8c, 0x08, 0x04, 0x93, 0xf2,
   0x78, 0x00, 0x63, 0x99, 0x02, 0x04, 0x63, 0xe7, 0x16, 0x05, 0xb3, 0x82,
   0x16, 0x41, 0x33, 0x83, 0x15, 0x01, 0x03, 0x36, 0x83, 0x00, 0x1d, 0xce,
   0x63, 0xee, 0xc2, 0x02, 0x63, 0x6c, 0xc5, 0x02, 0x11, 0x8d, 0x83, 0x38,
   0x03, 0x00, 0x63, 0xf4, 0xc7, 0x02, 0xe3, 0x08, 0x08, 0xfc, 0x41, 0x03,
   0x3e, 0x93, 0x1d, 0x8e, 0x83, 0x42, 0x03, 0x00, 0x23, 0x00, 0x57, 0x00,
   0x05, 0x03, 0x05, 0x07, 0x7d, 0x18, 0x63, 0x04, 0x08, 0x00, 0x7d, 0x16,
   0x75, 0xf6, 0x81, 0x47, 0x7d, 0xb7, 0x91, 0x8f, 0x6d, 0xb7, 0x09, 0xc5,
   0x09, 0x45, 0x82, 0x80, 0x05, 0x45, 0x82, 0x80, 0x01, 0x45, 0x82, 0x80,
   0x83, 0xb2]

def offsets : List Nat :=
  [0, 2, 6, 10, 14, 18, 22, 26, 28, 30, 32, 36, 40,
   44, 48, 52, 56, 60, 64, 68, 70, 74, 76, 80, 84, 88,
   90, 94, 98, 102, 106, 110, 114, 118, 120, 124, 128, 130, 134,
   138, 142, 144, 146, 148, 152, 156, 158, 160, 162, 166, 168, 170,
   172, 174, 176, 178, 180, 182, 184, 186, 188, 190]

def halfword (i : Nat) : BitVec 16 := fetchBytes[i+1]! ++ fetchBytes[i]!

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_MV (rhs, dst) => execute_C_MV rhs dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_SRLI (imm, dst) => execute_C_SRLI imm dst
    | .C_XOR (rhs, dst) => execute_C_XOR rhs dst
    | .C_AND (rhs, dst) => execute_C_AND rhs dst
    | .C_SUB (dst, src) => execute_C_SUB dst src
    | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_J off => execute_C_J off
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, ← encdec_backwards (halfword (offset + 2) ++ low))

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_Base word => return some (4, ← encdec_backwards word)
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | _ => return none

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, dataWidth) => execute_STORE imm src dst dataWidth
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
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
  | .LOAD (imm, src, _, _, dataWidth) =>
    let ptr ← rX_bits src
    return ⟨pc, width, some (ptr + sign_extend (m := 64) imm, dataWidth), none⟩
  | .STORE (imm, _, dst, dataWidth) =>
    let ptr ← rX_bits dst
    return ⟨pc, width, none, some (ptr + sign_extend (m := 64) imm, dataWidth)⟩
  | _ => return ⟨pc, width, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← observed (if (← get_arch_pc ()).toNat % 4 = 0 then 4 else width) inst
    if ← retireDecoded scalar width inst then return some event else return none
  | none => return none

inductive Steps (resume : Word) : RAMMachine → List Access → RAMMachine → Prop where
  | returned (s) : s.regs.get? .PC = some resume → Steps resume s [] s
  | step {s t u : RAMMachine} {event : Access} {rest : List Access} :
      s.regs.get? .PC ≠ some resume →
      fetchedStep.run s = .ok (some event) t →
      Steps resume t rest u →
      Steps resume s (event :: rest) u

structure Guest where
  machine : RAMMachine
  mapping : LinuxMapping
  physicalAt : Word → Word
  footprint : Nat → Prop
  arenaExtent : Nat
  dstExtent : Nat
  publicHeader : Nat → Prop
  payloadLoan : Nat → Prop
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
  keyOf l (r .x2) (r .x10) (r .x11) (r .x12) (r .x13) (r .x14) (read64 s)

def ReadScope (k : Public) (a : Word) (width : Nat) : Prop :=
  ((width = 8 ∧ a.toNat % 8 = 0) ∨ width = 1) ∧
    ∃ region ∈ dataLoans .linuxRV k, Within region a width

/-- Platform grants are scoped to the entry guest's live RAM and may be
reused only while its protected physical footprint and controls agree. -/
structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  linkEntry : l.linkedEntry = linkedEntry .linuxRV
  linkCall : l.linkedCall = linkedCall .linuxRV
  pc : s.machine.regs.get? .PC = some l.actualEntry
  link : s.machine.regs.get? .x1 = some (continuation l)
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17],
    (s.machine.regs.get? r).isSome
  geometry : Geometry .linuxRV (key l s)
  borrowed : Borrowed .linuxRV (key l s) s.outside
  arenaExtent : (key l s).values.arenaExtent = s.arenaExtent
  dstExtent : (key l s).values.destinationExtent = s.dstExtent
  provenance : Provenance (key l s) (read64 s) s.publicHeader s.payloadLoan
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
  code : ∀ i < fetchBytes.length,
    liveByte s s.machine (address l.actualEntry i) = fetchBytes[i]! ∧
    s.footprint (s.physicalAt (address l.actualEntry i)).toNat
  fetchGrant : ∀ m, ProtectedFrame s.footprint s.machine m → ∀ i ∈ offsets,
    InitialFetchGranules (view s m) m (address l.actualEntry i) (halfword i) (halfword (i+2))
  readGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ a w, ReadScope (key l s) a w →
      OrdinaryRead (view s m) m a w (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  protectedRead : ∀ a w, ReadScope (key l s) a w →
    ∀ i < w, s.footprint (s.physicalAt (address a i)).toNat
  byteGrant : ∀ m, ProtectedFrame s.footprint s.machine m →
    ∀ a, (destinationRegion (key l s)).Contains a → OrdinaryByteWrite m a (s.physicalAt a)
  writeUnprotected : ∀ a, (destinationRegion (key l s)).Contains a →
    ¬ s.footprint (s.physicalAt a).toNat
  noSynonym : ∀ a, (destinationRegion (key l s)).Contains a → ∀ other,
    s.physicalAt a = s.physicalAt other → a = other

def frame (s t : Guest) : Prop :=
  ProtectedFrame s.footprint s.machine t.machine ∧
  {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine ∧
  {t with machine := s.machine} = s

def machine : Model .linuxRV where
  State := Guest
  image := (fetchBytes.take 192).map UInt8.ofBitVec
  entry := Loaded
  key := key
  outside := Guest.outside
  publicHeader := Guest.publicHeader
  payloadLoan := Guest.payloadLoan
  run := fun l s es t => Steps (continuation l) s.machine es t.machine ∧ {t with machine := s.machine} = s
  byte := fun s => liveByte s s.machine
  word := read64
  status := fun s => reg s.machine .x10
  abi := fun l s t => t.machine.regs.get? .PC = some (continuation l) ∧ frame s t
  frame := frame
  ordinary := fun base e => ∃ i ∈ offsets, e.pc = address base i ∧
    e.width = (if e.pc.toNat % 4 = 0 ∨ !isRVC (halfword i) then 4 else 2)

def LinuxExpected : Prop := Baseline.Equal (requirements machine)

end Quic.StreamRead.RISCV64
