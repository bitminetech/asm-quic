import Expected.QuicHeapAllocLinked
import Models.RISCV64StableRAM

noncomputable section
namespace Quic.HeapAlloc.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Equal)
open Quic.Put24.Contract (Load)

structure Invocation where
  initial : RAMMachine
  extent : Nat
  physical : Address → Address
  footprint : Nat → Prop

def read (a : Invocation) (s : RAMMachine) (v : Address) : BitVec 8 :=
  (s.mem[(a.physical v).toNat]?).getD 0

def bytes (a : Invocation) (s : RAMMachine) : Bytes :=
  fun i => if i < 2^64 then UInt8.ofBitVec (read a s (BitVec.ofNat 64 i)) else 0

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def mapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨read a s, fun _ => True, fun _ => True⟩

def imageBytes : List (BitVec 8) :=
  [0x83, 0x36, 0x85, 0x3b, 0x83, 0xb5, 0x05, 0x00, 0x13, 0x87, 0x06, 0xff, 0x63, 0x66, 0xb7, 0x0c, 0x93, 0x85, 0x05, 0x01, 0x13, 0x07, 0x60, 0x00, 0x93, 0x07, 0x00, 0x04, 0x63, 0xf8, 0xb7, 0x00, 0xb3, 0x87, 0xf7, 0x00, 0x13, 0x07, 0x17, 0x00, 0x6f, 0xf0, 0x5f, 0xff, 0x13, 0x08, 0x07, 0x00, 0x93, 0x08, 0x85, 0x3c, 0x93, 0x02, 0xf0, 0xff, 0x13, 0x13, 0x37, 0x00, 0x33, 0x83, 0x68, 0x00, 0x83, 0x33, 0x03, 0x00, 0x63, 0x9a, 0x53, 0x00, 0x63, 0x88, 0xd7, 0x08, 0xb3, 0x87, 0xf7, 0x00, 0x13, 0x07, 0x17, 0x00, 0x6f, 0xf0, 0x5f, 0xfe, 0x83, 0x36, 0x05, 0x3b, 0xb3, 0x06, 0xd5, 0x00, 0xb3, 0x85, 0x76, 0x00, 0x03, 0xb3, 0x85, 0x00, 0x93, 0x13, 0x37, 0x00, 0xb3, 0x83, 0x78, 0x00, 0x23, 0xb0, 0x63, 0x00, 0x63, 0x06, 0x53, 0x00, 0x33, 0x83, 0x66, 0x00, 0x23, 0x38, 0x53, 0x00, 0x63, 0x0c, 0x07, 0x03, 0x13, 0x07, 0xf7, 0xff, 0x93, 0xd7, 0x17, 0x00, 0x33, 0x83, 0xf5, 0x00, 0x23, 0x20, 0xe3, 0x00, 0x93, 0x03, 0x10, 0x00, 0x23, 0x22, 0x73, 0x00, 0x23, 0x34, 0x53, 0x00, 0x23, 0x38, 0x53, 0x00, 0x33, 0x03, 0xd3, 0x40, 0x93, 0x13, 0x37, 0x00, 0xb3, 0x83, 0x78, 0x00, 0x23, 0xb0, 0x63, 0x00, 0x6f, 0xf0, 0xdf, 0xfc, 0x23, 0xa0, 0x05, 0x01, 0x23, 0xa2, 0x05, 0x00, 0x03, 0x37, 0x05, 0x3c, 0x33, 0x07, 0xf7, 0x00, 0x23, 0x30, 0xe5, 0x3c, 0xb3, 0x85, 0xa5, 0x40, 0x93, 0x85, 0x05, 0x01, 0x6f, 0x00, 0x80, 0x00, 0x93, 0x05, 0x00, 0x00, 0x23, 0x30, 0xb6, 0x00, 0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00]

def sites : List Nat := (List.range 58).map (· * 4)

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

def imageWord (offset : Nat) : BitVec 32 := halfword (offset + 2) ++ halfword offset

def buffers (base : Address) (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨base, reg s .x10, reg s .x11, reg s .x12, reg s .x2, reg s .x1, a.extent⟩

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, 4, match off with
    | 0 => some (.read, reg s .x10 + 952, 8)
    | 4 => some (.read, reg s .x11, 8)
    | 64 => some (.read, reg s .x6, 8)
    | 88 => some (.read, reg s .x10 + 944, 8)
    | 100 => some (.read, reg s .x11 + 8, 8)
    | 112 => some (.write, reg s .x7, 8)
    | 124 => some (.write, reg s .x6 + 16, 8)
    | 144 => some (.write, reg s .x6, 4)
    | 152 => some (.write, reg s .x6 + 4, 4)
    | 156 => some (.write, reg s .x6 + 8, 8)
    | 160 => some (.write, reg s .x6 + 16, 8)
    | 176 => some (.write, reg s .x7, 8)
    | 184 => some (.write, reg s .x11, 4)
    | 188 => some (.write, reg s .x11 + 4, 4)
    | 192 => some (.read, reg s .x10 + 960, 8)
    | 200 => some (.write, reg s .x10 + 960, 8)
    | 220 => some (.write, reg s .x12, 8)
    | _ => none⟩

/-- Dispatch to the pinned Sail instruction handlers present in this leaf. -/
def executeLeaf : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .SHIFTIOP (imm, src, dst, .SLLI) => execute_SHIFTIOP imm src dst .SLLI
  | .SHIFTIOP (imm, src, dst, .SRLI) => execute_SHIFTIOP imm src dst .SRLI
  | .RTYPE (rhs, lhs, dst, .ADD) => execute_RTYPE rhs lhs dst .ADD
  | .RTYPE (rhs, lhs, dst, .SUB) => execute_RTYPE rhs lhs dst .SUB
  | .BTYPE (off, rhs, lhs, .BEQ) => execute_BTYPE off rhs lhs .BEQ
  | .BTYPE (off, rhs, lhs, .BNE) => execute_BTYPE off rhs lhs .BNE
  | .BTYPE (off, rhs, lhs, .BLTU) => execute_BTYPE off rhs lhs .BLTU
  | .BTYPE (off, rhs, lhs, .BGEU) => execute_BTYPE off rhs lhs .BGEU
  | .JAL (off, dst) => execute_JAL off dst
  | .JALR (off, src, dst) => execute_JALR off src dst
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
  w = 8 ∧ v.toNat % 8 = 0 ∧
    (inside p.stateRegion v w ∨ inside p.requestRegion v w)

def siteWrite (p : Buffers) (v : Address) (w : Nat) : Prop :=
  (w = 4 ∧ v.toNat % 4 = 0 ∨ w = 8 ∧ v.toNat % 8 = 0) ∧
    (inside p.stateRegion v w ∨ inside p.payloadRegion v w)

structure LoadedEntry (load : Load .linuxRV) (a : Invocation) : Prop where
  pc : a.initial.regs.get? .PC = some load.actualEntry
  stateReg : a.initial.regs.get? .x10 = some (buffers load.actualEntry a).state
  requestReg : a.initial.regs.get? .x11 = some (buffers load.actualEntry a).requested
  outputReg : a.initial.regs.get? .x12 = some (buffers load.actualEntry a).payload
  stackReg : a.initial.regs.get? .x2 = some (buffers load.actualEntry a).stack
  linked : Linked load (buffers load.actualEntry a) (read a a.initial)
  leases : Leases (buffers load.actualEntry a) imageBytes.length 0
  heap : Nonempty (Heap (stateBytes (bytes a a.initial) (buffers load.actualEntry a))
    (buffers load.actualEntry a).extent)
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
  fetch : ∀ s, ProtectedFrame a.footprint a.initial s → ∀ off ∈ sites,
    let pc := load.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (halfword off) (halfword (off+2))
  loads : ∀ s, ProtectedFrame a.footprint a.initial s → ∀ v w,
    siteRead (buffers load.actualEntry a) v w →
    OrdinaryRead (mapping a s) s v w (.Load .Data) ∧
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
  statusWord := fun (_, t) => reg t .x10
  returned := fun load a (_, t) => t.regs.get? .PC = some (returnPC load) ∧
    t.regs.get? .x1 = some (returnPC load) ∧ ProtectedFrame a.footprint a.initial t
  externalActions := fun load es => es.filterMap fun e =>
    if e.pc ∈ sites.map (fun off => load.actualEntry + BitVec.ofNat 64 off) then none else some .os

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.HeapAlloc.RISCV64
