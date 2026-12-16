import Models.RISCV64Resident
import Expected.QuicRangesAddImages
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs)

def image : List UInt8 :=
  [0x03, 0xb8, 0x05, 0x01, 0x91, 0x48, 0x63, 0x05, 0x18, 0x01, 0x99, 0x48,
   0x63, 0x11, 0x18, 0x0f, 0x83, 0x46, 0x05, 0x00, 0x63, 0x6d, 0xd8, 0x0c,
   0x90, 0x65, 0x8c, 0x61, 0x63, 0x69, 0xb6, 0x0c, 0x13, 0x07, 0x85, 0x00,
   0x93, 0x97, 0x46, 0x00, 0xba, 0x97, 0x63, 0x02, 0xf7, 0x04, 0x83, 0x32,
   0x87, 0x00, 0x63, 0xf4, 0xb2, 0x00, 0x41, 0x07, 0xcd, 0xbf, 0x83, 0x38,
   0x07, 0x00, 0x63, 0x68, 0x16, 0x03, 0x63, 0xf3, 0xb8, 0x00, 0xc6, 0x85,
   0x63, 0x73, 0x56, 0x00, 0x16, 0x86, 0x13, 0x08, 0x07, 0x01, 0x63, 0x04,
   0xf8, 0x06, 0x83, 0x38, 0x08, 0x00, 0x63, 0x60, 0x16, 0x07, 0x83, 0x32,
   0x88, 0x00, 0x63, 0x73, 0x56, 0x00, 0x16, 0x86, 0x41, 0x08, 0xfd, 0x16,
   0xdd, 0xb7, 0x63, 0x80, 0x06, 0x03, 0x85, 0x06, 0x3e, 0x88, 0x63, 0x06,
   0xe8, 0x06, 0x41, 0x18, 0x83, 0x38, 0x08, 0x00, 0x83, 0x32, 0x88, 0x00,
   0x23, 0x38, 0x18, 0x01, 0x23, 0x3c, 0x58, 0x00, 0xed, 0xb7, 0x91, 0x48,
   0x63, 0x11, 0x18, 0x07, 0x63, 0x13, 0xf7, 0x00, 0x41, 0x17, 0x83, 0xb8,
   0x07, 0xff, 0x63, 0xf3, 0xb8, 0x00, 0xc6, 0x85, 0x83, 0xb2, 0x87, 0xff,
   0x63, 0x73, 0x56, 0x00, 0x16, 0x86, 0x93, 0x06, 0x87, 0xff, 0x89, 0x8e,
   0x91, 0x82, 0x85, 0x06, 0x3e, 0x88, 0x93, 0x08, 0x07, 0x01, 0x63, 0x82,
   0x08, 0x03, 0x63, 0x80, 0xf8, 0x02, 0x63, 0x13, 0xf8, 0x00, 0x41, 0x18,
   0x83, 0x32, 0x08, 0x00, 0x23, 0xb0, 0x58, 0x00, 0x83, 0x32, 0x88, 0x00,
   0x23, 0xb4, 0x58, 0x00, 0x41, 0x08, 0xc1, 0x08, 0xcd, 0xb7, 0x0c, 0xe3,
   0x10, 0xe7, 0x23, 0x00, 0xd5, 0x00, 0x01, 0x45, 0x82, 0x80, 0x09, 0x45,
   0x82, 0x80, 0x05, 0x45, 0x82, 0x80, 0x13, 0x00]

def offsets : List Nat :=
  [0, 4, 6, 10, 12, 16, 20, 24, 26, 28, 32, 36, 40, 42, 46, 50,
   54, 56, 58, 62, 66, 70, 72, 76, 78, 82, 86, 90, 94, 98, 102, 104,
   106, 108, 110, 114, 116, 118, 122, 124, 128, 132, 136, 140, 142, 144, 148, 152,
   154, 158, 162, 164, 168, 172, 174, 178, 180, 182, 184, 186, 190, 194, 198, 202,
   204, 208, 212, 216, 220, 222, 224, 226, 228, 230, 234, 236, 238, 240, 242, 244]

def atOffset (base : Word) (off : Nat) : Word := base + BitVec.ofNat 64 off

def halfword (off : Nat) : BitVec 16 := image[off + 1]!.toBitVec ++ image[off]!.toBitVec

/-- All compressed instructions retire through the pinned Sail expansion. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_J offset => execute_C_J offset
    | .C_ADD (dst, src) => execute_C_ADD dst src
    | .C_SUB (dst, src) => execute_C_SUB dst src
    | .C_MV (dst, src) => execute_C_MV dst src
    | .C_JR src => execute_C_JR src
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_SRLI (imm, dst) => execute_C_SRLI imm dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def execute (raw : instruction) : SailM ExecutionResult :=
  match expand raw with
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, ← encdec_compressed_backwards word)
  | .F_Base word => return some (4, ← encdec_backwards word)
  | _ => pure none

def observe (pc : Word) (width : Nat) (raw : instruction) : SailM Obs := do
  let accessed ← match expand raw with
    | .LOAD (imm, src, _, _, size) =>
      pure [⟨.read, (← rX_bits src) + imm.signExtend 64, size⟩]
    | .STORE (imm, _, src, size) =>
      pure [⟨.write, (← rX_bits src) + imm.signExtend 64, size⟩]
    | _ => pure []
  return ⟨⟨.fetch, pc, if pc.toNat % 4 = 0 then 4 else width⟩, accessed, []⟩

def continuation (load : Load .linuxRV) : Word := load.actualCall + 4

def transition (load : Load .linuxRV) (s : RAMMachine)
    (trace : Obs) (t : RAMMachine) : Prop :=
  ∃ off ∈ offsets, ∃ width ins,
    let pc := atOffset load.actualEntry off
    pc ≠ continuation load ∧ s.regs.get? .PC = some pc ∧
    fetchDecode.run s = .ok (some (width, ins)) s ∧
    (observe pc width ins).run s = .ok trace s ∧
    (retireFetched execute).run s = .ok true t

/-- Coherent virtual byte projection. A list loan has contiguous, unaliased
    physical backing. All ordinary RAM grants are indexed by the live state. -/
structure Invocation where
  state : RAMMachine
  translate : Word → Option Word
  mapping : RAMMachine → LinuxMapping
  footprint : Nat → Prop
  list : Word
  request : Word
  listPhysical : Word

def bytes (c : Invocation) (s : RAMMachine) : ByteMemory := fun address =>
  if address < 2^64 then
    UInt8.ofBitVec (((c.translate (BitVec.ofNat 64 address)).bind fun p => s.mem[p.toNat]?).getD 0)
  else 0

def layout (load : Load .linuxRV) (c : Invocation) : Layout :=
  ⟨c.list, c.request, (c.state.regs.get? .x2).getD 0, load.actualEntry, continuation load⟩

def stable (c : Invocation) (s : RAMMachine) : Prop :=
  ResidentFrame c.footprint c.state s

def readGrant (c : Invocation) (s : RAMMachine) (address : Word) (width : Nat) : Prop :=
  OrdinaryRead (c.mapping s) s address width (.Load .Data) ∧
  (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s ∧
  (address.toNat % width = 0) ∧
  ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ s.regs.get? .cur_privilege = some .User ∧
    (translationMode .User).run s = .ok mode s

structure Admitted (load : Load .linuxRV) (c : Invocation) : Prop where
  linked : Linked .linuxRV load (bytes c c.state) (layout load c)
  pc : c.state.regs.get? .PC = some load.actualEntry
  args : c.state.regs.get? .x10 = some c.list ∧ c.state.regs.get? .x11 = some c.request
  link : c.state.regs.get? .x1 = some (continuation load)
  alignedEntry : load.actualEntry.toNat % 4 = 0
  alignedReturn : Sail.BitVec.access (continuation load) 0 = 0#1
  coherent : ∀ s, stable c s → ∀ a, (c.mapping s).byteAt a = (bytes c s a.toNat).toBitVec
  physicalRegion : (Quic.Baseline.Region.mk c.listPhysical (listBytes (bytes c c.state) (layout load c))).Valid
  listProjection : ∀ i, i < listBytes (bytes c c.state) (layout load c) →
    c.translate (c.list + BitVec.ofNat 64 i) = some (c.listPhysical + BitVec.ofNat 64 i)
  noSynonyms : ∀ a i, i < listBytes (bytes c c.state) (layout load c) →
    c.translate a = some (c.listPhysical + BitVec.ofNat 64 i) → a = c.list + BitVec.ofNat 64 i
  listNotProtected : ∀ i, i < listBytes (bytes c c.state) (layout load c) →
    ¬ c.footprint (c.listPhysical + BitVec.ofNat 64 i).toNat
  fetchGrants : ∀ s off, stable c s → off ∈ offsets →
    s.regs.get? .PC = some (atOffset load.actualEntry off) →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
    InitialFetchGranules (c.mapping s) s (atOffset load.actualEntry off)
      (halfword off) (halfword (off + 2))
  listReads : ∀ s i width, stable c s → width = 1 ∨ width = 8 →
    i + width ≤ listBytes (bytes c c.state) (layout load c) → i % width = 0 →
    readGrant c s (c.list + BitVec.ofNat 64 i) width
  requestReads : ∀ s i, stable c s → i = 0 ∨ i = 8 ∨ i = 16 →
    readGrant c s (c.request + BitVec.ofNat 64 i) 8
  listWriteCount : ∀ s, stable c s → OrdinaryByteWrite s c.list c.listPhysical
  listWriteWords : ∀ s i, stable c s → i + 8 ≤ listBytes (bytes c c.state) (layout load c) →
    i % 8 = 0 → OrdinaryWordWrite s (c.list + BitVec.ofNat 64 i) (c.listPhysical + BitVec.ofNat 64 i)

def registered : Model .linuxRV where
  Entry := Invocation
  State := RAMMachine
  image := image
  layout := layout
  initial := Invocation.state
  admitted := Admitted
  step := fun load _ => transition load
  before := fun c => bytes c c.state
  after := bytes
  complete := fun load _ t => t.regs.get? .PC = some (continuation load)
  abi := fun load c t => t.regs.get? .PC = some (continuation load) ∧ stable c t
  status := fun t => (t.regs.get? .x10).getD 0
  bound := 256

end Quic.RangesAdd.RISCV64
