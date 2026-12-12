import Expected.QuicHeapFreeLinked
import Models.RISCV64StableRAM

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.HeapAlloc Registered
open Quic.Baseline (Equal)
open Quic.Put24.Contract (Load)

def mappedRead (physical : Address → Address) (s : RAMMachine) (v : Address) : BitVec 8 :=
  (s.mem[(physical v).toNat]?).getD 0

def mappedBytesView (physical : Address → Address) (s : RAMMachine) : Bytes :=
  fun i => if i < 2^64 then UInt8.ofBitVec (mappedRead physical s (BitVec.ofNat 64 i)) else 0

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

structure Invocation where
  initial : RAMMachine
  extent : Nat
  physical : Address → Address
  footprint : Nat → Prop
  heap : Heap (fun a =>
    mappedBytesView physical initial ((reg initial .x10).toNat + a)) extent

def read (a : Invocation) := mappedRead a.physical
def bytes (a : Invocation) := mappedBytesView a.physical

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨read a s, fun _ => True, fun _ => True⟩

def imageBytes : List (BitVec 8) :=
  [0x8c, 0x61, 0xd5, 0xcd, 0x2a, 0x86, 0x83, 0x38, 0x06, 0x3b, 0x33, 0x85,
   0x15, 0x41, 0x41, 0x15, 0xb2, 0x98, 0x83, 0x37, 0x86, 0x3b, 0x01, 0x43,
   0x13, 0xf8, 0x17, 0x00, 0x63, 0x15, 0x08, 0x00, 0x85, 0x83, 0x05, 0x03,
   0xd5, 0xbf, 0x93, 0x03, 0x86, 0x3c, 0x33, 0x87, 0xa8, 0x00, 0x83, 0x62,
   0x07, 0x00, 0x85, 0x47, 0xb3, 0x97, 0x57, 0x00, 0x03, 0x38, 0x06, 0x3c,
   0x33, 0x08, 0xf8, 0x40, 0x23, 0x30, 0x06, 0x3d, 0x63, 0xfa, 0x62, 0x04,
   0x85, 0x47, 0xb3, 0x97, 0x57, 0x00, 0xa9, 0x8f, 0x33, 0x88, 0xf8, 0x00,
   0x03, 0x67, 0x48, 0x00, 0x21, 0xc3, 0x03, 0x67, 0x08, 0x00, 0x63, 0x1d,
   0x57, 0x02, 0x83, 0x35, 0x88, 0x00, 0x03, 0x36, 0x08, 0x01, 0x7d, 0x57,
   0x63, 0x06, 0xe6, 0x00, 0xb3, 0x86, 0xc8, 0x00, 0x8c, 0xe6, 0x29, 0xa0,
   0x93, 0x96, 0x32, 0x00, 0x9e, 0x96, 0x8c, 0xe2, 0x63, 0x85, 0xe5, 0x00,
   0xb3, 0x86, 0xb8, 0x00, 0x90, 0xea, 0x23, 0x22, 0x08, 0x00, 0x63, 0xf3,
   0xa7, 0x00, 0x3e, 0x85, 0x85, 0x02, 0x7d, 0xb7, 0x33, 0x87, 0xa8, 0x00,
   0x23, 0x20, 0x57, 0x00, 0x85, 0x47, 0x5c, 0xc3, 0x93, 0x96, 0x32, 0x00,
   0x9e, 0x96, 0x9c, 0x62, 0x1c, 0xe7, 0xfd, 0x55, 0x0c, 0xeb, 0x63, 0x85,
   0xb7, 0x00, 0xb3, 0x85, 0xf8, 0x00, 0x88, 0xe9, 0x88, 0xe2, 0x01, 0x45,
   0x82, 0x80, 0x01, 0x00]

def sites : List Nat := [0, 2, 4, 6, 10, 14, 16, 18, 22, 24, 28, 32, 34, 36, 38, 42, 46, 50, 52, 56, 60, 64, 68, 72, 74, 78, 80, 84, 88, 90, 94, 98, 102, 106, 108, 112, 116, 118, 120, 124, 126, 128, 132, 136, 138, 142, 146, 148, 150, 152, 156, 160, 162, 164, 168, 170, 172, 174, 176, 178, 182, 186, 188, 190, 192]

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

def imageWord (offset : Nat) : BitVec 32 := halfword (offset + 2) ++ halfword offset

def buffers (base : Address) (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨base, reg s .x10, reg s .x11, reg s .x2, reg s .x1, a.extent⟩

def instructionWidth (off : Nat) : Nat :=
  if isRVC (halfword off) then 2 else 4

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then 4 else instructionWidth off

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, fetchWidth pc off, match off with
    | 0 => [(.read, reg s .x11, 8)]
    | 6 => [(.read, reg s .x12 + 944, 8)]
    | 18 => [(.read, reg s .x12 + 952, 8)]
    | 46 => [(.read, reg s .x14, 4)]
    | 56 => [(.read, reg s .x12 + 960, 8)]
    | 64 => [(.write, reg s .x12 + 960, 8)]
    | 84 => [(.read, reg s .x16 + 4, 4)]
    | 90 => [(.read, reg s .x16, 4)]
    | 98 => [(.read, reg s .x16 + 8, 8)]
    | 102 => [(.read, reg s .x16 + 16, 8)]
    | 116 => [(.write, reg s .x13 + 8, 8)]
    | 126 => [(.write, reg s .x13, 8)]
    | 136 => [(.write, reg s .x13 + 16, 8)]
    | 138 => [(.write, reg s .x16 + 4, 4)]
    | 156 => [(.write, reg s .x14, 4)]
    | 162 => [(.write, reg s .x14 + 4, 4)]
    | 170 => [(.read, reg s .x13, 8)]
    | 172 => [(.write, reg s .x14 + 8, 8)]
    | 176 => [(.write, reg s .x14 + 16, 8)]
    | 186 => [(.write, reg s .x11 + 16, 8)]
    | 188 => [(.write, reg s .x13, 8)]
    | _ => []⟩

/-- The pinned compressed instruction handlers supply the expanded instruction. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_SW (imm, src, dst) => execute_C_SW imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_J offset => execute_C_J offset
    | .C_ADD (dst, src) => execute_C_ADD dst src
    | .C_XOR (dst, src) => execute_C_XOR dst src
    | .C_MV (dst, src) => execute_C_MV dst src
    | .C_JR src => execute_C_JR src
    | .C_SRLI (imm, dst) => execute_C_SRLI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def executeLeaf (inst : instruction) : SailM ExecutionResult :=
  match expand inst with
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def retire : SailM Bool := retireFetched executeLeaf

inductive Steps (base : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | nil (s) : Steps base [] s s
  | next {s u t : RAMMachine} {offset : Nat} {tail : List Event}
    (site : offset ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 offset))
    (executed : retire.run s = .ok true u)
    (rest : Steps base tail u t) :
    Steps base (observe (base + BitVec.ofNat 64 offset) offset s :: tail) s t

def patch (s : RAMMachine) (physical : Address) (w : Nat) (v : BitVec (8*w)) : RAMMachine :=
  (List.range w).foldl
    (fun m i => patchRAM m (physical + BitVec.ofNat 64 i)
      ((v >>> (8 * i)).setWidth 8)) s

/-- A stable, ordinary RAM store grant. Sail still computes the virtual address,
width and value inside its instruction handler before issuing the access. -/
structure StoreGrant (s : RAMMachine) (address physical : Address) (width : Nat) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) width (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ v : BitVec (8*width),
    (mem_write_value (.Physaddr physical) width v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patch s physical width v)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  page : (split_on_page_boundary address width).run s = .ok (width, 0) s

def siteRead (p : Buffers) (v : Address) (w : Nat) : Prop :=
  (w = 4 ∨ w = 8) ∧ v.toNat % w = 0 ∧
    (inside p.stateRegion v w ∨ inside p.offsetRegion v w)

def siteWrite (p : Buffers) (v : Address) (w : Nat) : Prop :=
  (w = 4 ∧ v.toNat % 4 = 0 ∨ w = 8 ∧ v.toNat % 8 = 0) ∧
    inside p.stateRegion v w

structure LoadedEntry (load : Load .linuxRV) (a : Invocation) : Prop where
  pc : a.initial.regs.get? .PC = some load.actualEntry
  stateReg : a.initial.regs.get? .x10 = some (buffers load.actualEntry a).state
  offsetReg : a.initial.regs.get? .x11 = some (buffers load.actualEntry a).offset
  stackReg : a.initial.regs.get? .x2 = some (buffers load.actualEntry a).stack
  linked : Linked load (buffers load.actualEntry a) (read a a.initial)
  leases : Leases (buffers load.actualEntry a) imageBytes.length 0
  offset : validOffset (bytes a a.initial) (buffers load.actualEntry a) a.heap
  alignedPC : load.actualEntry.toNat % 4 = 0
  alignedStack : (buffers load.actualEntry a).stack.toNat % 16 = 0
  link : a.initial.regs.get? .x1 = some (returnPC load)
  alignedLink : Sail.BitVec.access (returnPC load) 0 = 0#1
  physicalInjective : ∀ v q w, siteWrite (buffers load.actualEntry a) v w →
    ∀ i < w, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v w, siteWrite (buffers load.actualEntry a) v w →
    ∀ i < w, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v w, siteWrite (buffers load.actualEntry a) v w →
    ∀ i < w, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  live : ∀ s, ProtectedFrame a.footprint a.initial s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  -- Ordinary user RAM uses the active translation mode without MPRV override.
  translation : ∀ s, ProtectedFrame a.footprint a.initial s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  protectedCode : ∀ i, i < imageBytes.length →
    a.footprint (a.physical (load.actualEntry + BitVec.ofNat 64 i)).toNat
  image : ∀ i, i < imageBytes.length →
    read a a.initial (load.actualEntry + BitVec.ofNat 64 i) = imageBytes[i]!
  fetch : ∀ s, ProtectedFrame a.footprint a.initial s → ∀ off ∈ sites,
    let pc := load.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (halfword off) (halfword (off+2))
  /-- Data grants read from the current physical backing at the virtual address.
      The value follows live guest memory across all writes. -/
  loads : ∀ s, ProtectedFrame a.footprint a.initial s → ∀ v w,
    siteRead (buffers load.actualEntry a) v w →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) w false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v w)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v w).run s = .ok (w, 0) s
  stores : ∀ s, ProtectedFrame a.footprint a.initial s → ∀ v w,
    siteWrite (buffers load.actualEntry a) v w → StoreGrant s v (a.physical v) w

def registered : Model .linuxRV where
  Initial := Invocation
  Final := Invocation × RAMMachine
  image := imageBytes.map UInt8.ofBitVec
  stackBytes := 0
  entry := LoadedEntry
  run := fun load a events (view, t) =>
    view = a ∧ Steps load.actualEntry events a.initial t ∧ t.regs.get? .PC = some (returnPC load)
  buffers := fun load a => buffers load.actualEntry a
  before := fun a => bytes a a.initial
  after := fun (a, t) => bytes a t
  heap := fun _ a => a.heap
  statusWord := fun (_, t) => reg t .x10
  returned := fun load a (_, t) => t.regs.get? .PC = some (returnPC load) ∧
    t.regs.get? .x1 = some (returnPC load) ∧ ProtectedFrame a.footprint a.initial t
  externalActions := fun load es => es.filterMap fun e =>
    if e.pc ∈ sites.map (fun off => load.actualEntry + BitVec.ofNat 64 off) then none else some .os

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.HeapFree.RISCV64
