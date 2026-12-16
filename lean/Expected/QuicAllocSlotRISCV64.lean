import Models.RISCV64Resident
import Expected.QuicAllocSlotLinked
import Models.QuicAllocSlotRISCV64

noncomputable section
namespace Quic.AllocSlot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Equal)
open Quic.Put24.Contract (Load)

structure Invocation where
  initial : RAMMachine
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

def key (base : Address) (a : Invocation) : Public :=
  let s := a.initial
  publicKey base (reg s .x10) (reg s .x11) (reg s .x12) (reg s .x13)
    (reg s .x2) (reg s .x1) (bytes a s)

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, 4, match off with
    | 0 => some (.read, reg s .x11, 8)
    | 4 => some (.read, reg s .x12, 8)
    | 16 => some (.read, reg s .x5 + 4, 4)
    | 36 => some (.read, reg s .x5, 4)
    | 44 => some (.write, reg s .x5, 4)
    | 52 => some (.write, reg s .x5 + 4, 4)
    | 64 => some (.write, reg s .x6, 8)
    | 80 => some (.write, reg s .x13, 8)
    | _ => none⟩

/-- Dispatch to the pinned Sail instruction handlers present in this leaf. -/
def executeLeaf : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .ADDIW (imm, src, dst) => execute_ADDIW imm src dst
  | .RTYPE (rhs, lhs, dst, .ADD) => execute_RTYPE rhs lhs dst .ADD
  | .RTYPE (rhs, lhs, dst, .SUB) => execute_RTYPE rhs lhs dst .SUB
  | .BTYPE (off, rhs, lhs, .BEQ) => execute_BTYPE off rhs lhs .BEQ
  | .BTYPE (off, rhs, lhs, .BNE) => execute_BTYPE off rhs lhs .BNE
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

def event (p : Public) (off : Nat) (data : Option (Access × Address × Nat) := none) : Event :=
  ⟨p.entry + BitVec.ofNat 64 off, 4, data⟩

def skipTrace (p : Public) (index : Nat) : List Event :=
  [event p 12, event p 16 (some (.read, p.table + BitVec.ofNat 64 (index*p.stride) + 4, 4)),
   event p 20, event p 24, event p 28, event p 32]

def scanTrace (p : Public) (index : Nat) : Nat → List Event
  | 0 => []
  | n+1 => skipTrace p index ++ scanTrace p (index+1) n

def zeroTrace (p : Public) (slot : Address) (i : Nat) : List Event :=
  [event p 56, event p 60, event p 64 (some (.write, slot + BitVec.ofNat 64 (8*(i+1)), 8)),
   event p 68, event p 72]

def successTrace (p : Public) (offset : Nat) : List Event :=
  let slot := p.table + BitVec.ofNat 64 offset
  [event p 12, event p 16 (some (.read, slot+4, 4)), event p 20,
   event p 36 (some (.read, slot, 4)), event p 40, event p 44 (some (.write, slot, 4)),
   event p 48, event p 52 (some (.write, slot+4, 4))] ++
  ((List.range (p.stride / 8 - 1)).reverse.flatMap (zeroTrace p slot)) ++
  [event p 76, event p 80 (some (.write, p.output, 8)), event p 84, event p 88]

def trace (p : Public) : List Event :=
  [event p 0 (some (.read, p.countPtr, 8)), event p 4 (some (.read, p.stridePtr, 8)), event p 8] ++
  scanTrace p 0 ((p.selected.map (· / p.stride)).getD p.count) ++
  match p.selected with
  | none => [event p 12, event p 92, event p 96]
  | some offset => successTrace p offset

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

def siteRead (p : Public) (v : Address) (w : Nat) : Prop :=
  (v = p.countPtr ∧ w = 8) ∨ (v = p.stridePtr ∧ w = 8) ∨
  ∃ i < p.count, ∃ h, (h = 0 ∨ h = 4) ∧ w = 4 ∧
    v = p.table + BitVec.ofNat 64 (i*p.stride+h)

def siteWrite (p : Public) (v : Address) (w : Nat) : Prop :=
  (v = p.output ∧ w = 8) ∨ ∃ i < p.count, ∃ j < p.stride/8,
    if j = 0 then ∃ h, (h = 0 ∨ h = 4) ∧ w = 4 ∧ v = p.table + BitVec.ofNat 64 (i*p.stride+h)
    else w = 8 ∧ v = p.table + BitVec.ofNat 64 (i*p.stride+8*j)

structure LoadedEntry (load : Load .linuxRV) (a : Invocation) : Prop where
  pc : a.initial.regs.get? .PC = some load.actualEntry
  -- The sparse Sail register map must contain the live ABI inputs.
  tableReg : a.initial.regs.get? .x10 = some (key load.actualEntry a).table
  countReg : a.initial.regs.get? .x11 = some (key load.actualEntry a).countPtr
  strideReg : a.initial.regs.get? .x12 = some (key load.actualEntry a).stridePtr
  outputReg : a.initial.regs.get? .x13 = some (key load.actualEntry a).output
  stackReg : a.initial.regs.get? .x2 = some (key load.actualEntry a).stack
  linked : Linked load (key load.actualEntry a) (read a a.initial)
  leases : Leases (key load.actualEntry a) imageBytes.length 0
  alignedPC : load.actualEntry.toNat % 4 = 0
  alignedStack : (key load.actualEntry a).stack.toNat % 16 = 0
  link : a.initial.regs.get? .x1 = some (returnPC load)
  alignedLink : Sail.BitVec.access (returnPC load) 0 = 0#1
  physicalInjective : ∀ v q w, siteWrite (key load.actualEntry a) v w →
    ∀ i < w, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v w, siteWrite (key load.actualEntry a) v w →
    ∀ i < w, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v w, siteWrite (key load.actualEntry a) v w →
    ∀ i < w, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  live : ∀ s, ResidentFrame a.footprint a.initial s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  -- Ordinary user RAM uses the active translation mode without MPRV override.
  translation : ∀ s, ResidentFrame a.footprint a.initial s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  fetch : ∀ s, ResidentFrame a.footprint a.initial s → ∀ off ∈ sites,
    let pc := load.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (halfword off) (halfword (off+2))
  loads : ∀ s, ResidentFrame a.footprint a.initial s → ∀ v w,
    siteRead (key load.actualEntry a) v w →
    OrdinaryRead (mapping a s) s v w (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v w).run s = .ok (w, 0) s
  stores : ∀ s, ResidentFrame a.footprint a.initial s → ∀ v w,
    siteWrite (key load.actualEntry a) v w → StoreGrant s v (a.physical v) w

def registered : Model .linuxRV where
  Initial := Invocation
  Final := Invocation × RAMMachine
  image := imageBytes.map UInt8.ofBitVec
  stackBytes := 0
  entry := LoadedEntry
  run := fun load a events (view, t) =>
    view = a ∧ Steps load.actualEntry events a.initial t ∧ t.regs.get? .PC = some (returnPC load)
  publicKey := fun load a => key load.actualEntry a
  trace := trace
  before := fun a => bytes a a.initial
  after := fun (a, t) => bytes a t
  statusWord := fun (_, t) => reg t .x10
  returned := fun load a (_, t) => t.regs.get? .PC = some (returnPC load) ∧
    t.regs.get? .x1 = some (returnPC load) ∧ ResidentFrame a.footprint a.initial t
  externalActions := fun load es => es.filterMap fun e =>
    if e.pc ∈ sites.map (fun off => load.actualEntry + BitVec.ofNat 64 off) then none else some .os

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.AllocSlot.RISCV64
