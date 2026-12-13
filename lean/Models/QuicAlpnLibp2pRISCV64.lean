import Models.RISCV64WordRAM
import Expected.QuicAlpnLibp2pBaseline

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

abbrev Word := Quic.Baseline.Address

set_option maxHeartbeats 2000000

/-- The complete function followed by two bytes of its final fetch granule. -/
def bytes : List (BitVec 8) := [
  0x94, 0x61, 0x81, 0x48, 0x11, 0x47, 0x63, 0xe3, 0xe6, 0x08, 0x41, 0x67,
  0x7d, 0x17, 0x63, 0x6f, 0xd7, 0x06, 0x03, 0x47, 0x05, 0x00, 0x83, 0x47,
  0x15, 0x00, 0x22, 0x07, 0x5d, 0x8f, 0xf9, 0x16, 0x63, 0x96, 0xe6, 0x06,
  0x09, 0x05, 0x03, 0x47, 0x05, 0x00, 0x2d, 0xc3, 0x05, 0x05, 0xfd, 0x16,
  0x63, 0xee, 0xe6, 0x04, 0x99, 0x47, 0x63, 0x17, 0xf7, 0x04, 0x83, 0x47,
  0x05, 0x00, 0x13, 0x08, 0xc0, 0x06, 0x63, 0x91, 0x07, 0x05, 0x83, 0x47,
  0x15, 0x00, 0x13, 0x08, 0x90, 0x06, 0x63, 0x9b, 0x07, 0x03, 0x83, 0x47,
  0x25, 0x00, 0x13, 0x08, 0x20, 0x06, 0x63, 0x95, 0x07, 0x03, 0x83, 0x47,
  0x35, 0x00, 0x13, 0x08, 0x00, 0x07, 0x63, 0x9f, 0x07, 0x01, 0x83, 0x47,
  0x45, 0x00, 0x13, 0x08, 0x20, 0x03, 0x63, 0x99, 0x07, 0x01, 0x83, 0x47,
  0x55, 0x00, 0x13, 0x08, 0x00, 0x07, 0x63, 0x93, 0x07, 0x01, 0x85, 0x48,
  0x3a, 0x95, 0x99, 0x8e, 0xd9, 0xfe, 0x11, 0xa0, 0x81, 0x48, 0x23, 0x30,
  0x16, 0x01, 0x01, 0x45, 0x82, 0x80, 0x13, 0x00]

def offsets : List Nat :=
  [0, 2, 4, 6, 10, 12, 14, 18, 22, 26, 28, 30, 32, 36, 38, 42, 44, 46, 48, 52, 54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94, 98, 102, 106, 110, 114, 118, 122, 126, 130, 132, 134, 136, 138, 140, 142, 146, 148]

def halfword (i : Nat) : BitVec 16 := bytes[i+1]! ++ bytes[i]!

def expand (i : instruction) : instruction :=
  let result := match i with
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_OR (src, dst) => execute_C_OR src dst
    | .C_ADD (src, dst) => execute_C_ADD src dst
    | .C_SUB (src, dst) => execute_C_SUB src dst
    | .C_J imm => execute_C_J imm
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs scalar => scalar
  | _ => i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .JAL (off, dst) => execute_JAL off dst
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, addr, size) => execute_STORE imm src addr size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .BTYPE (off, rhs, lhs, op) => execute_BTYPE off rhs lhs op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, ← encdec_compressed_backwards word)
  | .F_Base word => return some (4, ← encdec_backwards word)
  | _ => return none

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def site (base : Word) (i : Nat) : Word := address base offsets[i]!

def widths : List Nat :=
  [2, 2, 2, 4, 2, 2, 4, 4, 4, 2, 2, 2, 4, 2, 4, 2, 2, 2, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 4, 2, 2]

def actualWidth (pc : Word) (width : Nat) : Nat :=
  if pc.toNat % 4 = 0 then 4 else width

def observe (s : RAMMachine) (pc : Word) (off width : Nat) : Access :=
  let src := reg s .x10
  let f := actualWidth pc width
  match off with
  | 0 => ⟨pc, f, some (reg s .x11, 8), none⟩
  | 18 | 38 | 58 => ⟨pc, f, some (src, 1), none⟩
  | 22 | 70 => ⟨pc, f, some (address src 1, 1), none⟩
  | 82 => ⟨pc, f, some (address src 2, 1), none⟩
  | 94 => ⟨pc, f, some (address src 3, 1), none⟩
  | 106 => ⟨pc, f, some (address src 4, 1), none⟩
  | 118 => ⟨pc, f, some (address src 5, 1), none⟩
  | 142 => ⟨pc, f, none, some (reg s .x12, 8)⟩
  | _ => ⟨pc, f, none, none⟩

structure State where
  cpu : RAMMachine
  physical : Word → Word
  executable : Word → Prop
  readable : Word → Prop
  footprint : Nat → Prop

def view (s : State) (live : RAMMachine) : LinuxMapping :=
  ⟨fun a => (live.mem[(s.physical a).toNat]?).getD 0, s.executable, s.readable⟩

def read (s : State) (a : Word) : Word := mappedBytes (view s s.cpu) a 8

def key (l : Load .linuxRV) (s : State) : Public :=
  let span := reg s.cpu .x10
  let count := reg s.cpu .x11
  let n := (read s count).toNat
  ⟨l.actualEntry, span, count, reg s.cpu .x12, reg s.cpu .x2, callReturn l, n,
    slice (view s s.cpu).byteAt span n⟩

def readScope (p : Public) (a : Word) (width : Nat) : Prop :=
  (width = 8 ∧ a = p.countPointer) ∨ (width = 1 ∧ (region p.span p.extent).Contains a)

/-- Fetch and data permissions are rooted in the caller's guest addresses.
The backing bytes for the fetch and input leases are protected from the output store. -/
structure Loaded (l : Load .linuxRV) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ ∃ c, l.linkedCall = linkedCall .linuxRV c
  pc : s.cpu.regs.get? .PC = some l.actualEntry
  link : s.cpu.regs.get? .x1 = some (callReturn l)
  align : l.actualEntry.toNat % 4 = 0
  returnAlign : (callReturn l).toNat % 2 = 0
  returnExec : s.executable (callReturn l)
  returnOutside : ¬ (region l.actualEntry 152).Contains (callReturn l)
  stackAlign : (reg s.cpu .x2).toNat % 16 = 0
  registers : ∀ r ∈ [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17], (s.cpu.regs.get? r).isSome
  geometry : EntryGeometry .linuxRV (key l s)
  code : ∀ i < bytes.length, (view s s.cpu).byteAt (address l.actualEntry i) = bytes[i]! ∧
    s.footprint (s.physical (address l.actualEntry i)).toNat
  misa : s.cpu.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.cpu.regs.get? .senvcfg = some 0
  menvcfg : s.cpu.regs.get? .menvcfg = some 0
  mstatus : ∃ bits : Word, s.cpu.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.cpu.regs.get? .cur_privilege = some .User
  mode : ∀ live, ControlsAgree s.cpu live →
    ∃ mode, (translationMode .User).run live = .ok mode live
  fetch : ∀ live, ProtectedFrame s.footprint s.cpu live → ∀ i ∈ offsets,
    InitialFetchGranules (view s live) live (address l.actualEntry i) (halfword i) (halfword (i+2))
  load : ∀ live, ProtectedFrame s.footprint s.cpu live →
    ∀ a width, readScope (key l s) a width →
      OrdinaryRead (view s live) live a width (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run live = .ok (.Virtaddr a) live
  store : ∀ live, ProtectedFrame s.footprint s.cpu live →
    OrdinaryWordWrite live (key l s).output (s.physical (key l s).output)
  storeLayout : ∀ j < 8,
    s.physical (address (key l s).output j) = address (s.physical (key l s).output) j ∧
    ¬ s.footprint (address (s.physical (key l s).output) j).toNat
  storeNoSynonym : ∀ x, ¬ (region (key l s).output 8).Contains x → ∀ j < 8,
    s.physical x ≠ address (s.physical (key l s).output) j

inductive Steps (entry resume : Word) : State → List Access → State → Prop where
  | returned (s : State) : s.cpu.regs.get? .PC = some resume → Steps entry resume s [] s
  | step {s t : State} {off n : Nat} {i : instruction} {live : RAMMachine} {events : List Access} :
      off ∈ offsets → s.cpu.regs.get? .PC = some (address entry off) →
      address entry off ≠ resume → fetchDecode.run s.cpu = .ok (some (n,i)) s.cpu →
      (retireFetched execute).run s.cpu = .ok true live →
      Steps entry resume {s with cpu := live} events t →
      Steps entry resume s (observe s.cpu (address entry off) off n :: events) t

def ordinary (base : Word) : List Word := offsets.map (address base)

end Quic.AlpnLibp2p.RISCV64
