import Models.RISCV64StableRAM
import Requirements.QuicShellSockaddr

noncomputable section
namespace Quic.ShellSockaddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

def bytes : List UInt8 :=
  [0x23,0xb0,0x05,0x00,0x23,0xb4,0x05,0x00,0x23,0xb8,0x05,0x00,0x23,0xbc,0x05,0x00,
   0x03,0x38,0x85,0x00,0x93,0x56,0x88,0x00,0x93,0xf6,0xf6,0x0f,0x13,0x77,0xf8,0x0f,
   0x22,0x07,0x33,0xe8,0xe6,0x00,0x23,0x91,0x05,0x01,0x14,0x61,0x19,0x47,0x63,0x8c,
   0xe6,0x00,0x09,0x47,0x23,0x90,0xe5,0x00,0x03,0x67,0x05,0x01,0xd8,0xc1,0x41,0x47,
   0x18,0xe2,0x01,0x45,0x82,0x80,0x29,0x47,0x23,0x90,0xe5,0x00,0x18,0x69,0x1c,0x6d,
   0x98,0xe5,0x9c,0xe9,0x71,0x47,0x18,0xe2,0x01,0x45,0x82,0x80]

def offsets : List Nat :=
  [0,4,8,12,16,20,24,28,32,34,38,42,44,46,50,52,56,60,62,64,66,68,70,72,76,78,80,82,84,86,88,90]

private abbrev r : BitVec 5 → regidx := .Regidx
private def compressedReg : cregidx → regidx
  | .Cregidx n => r (n.zeroExtend 5 + 8)

private def compressedOffset (n : BitVec 5) (shift : Nat) : BitVec 12 :=
  n.zeroExtend 12 <<< shift

/-- Sail's execute-as expansions for the compressed forms in the linked image. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, rs, rd, u, width) => execute_LOAD imm rs rd u width
  | .STORE (imm, rs, p, width) => execute_STORE imm rs p width
  | .BTYPE (imm, a, b, .BEQ) => execute_BTYPE imm a b .BEQ
  | .SHIFTIOP (imm, rs, rd, .SRLI) => execute_SHIFTIOP imm rs rd .SRLI
  | .ITYPE (imm, rs, rd, .ANDI) => execute_ITYPE imm rs rd .ANDI
  | .RTYPE (b, a, rd, .OR) => execute_RTYPE b a rd .OR
  | .C_LD (off, p, d) => execute_LOAD (compressedOffset off 3) (compressedReg p) (compressedReg d) false 8
  | .C_SD (off, p, v) => execute_STORE (compressedOffset off 3) (compressedReg v) (compressedReg p) 8
  | .C_SW (off, p, v) => execute_STORE (compressedOffset off 2) (compressedReg v) (compressedReg p) 4
  | .C_SLLI (off, rd) => execute_SHIFTIOP off rd rd .SLLI
  | .C_LI (value, rd) => execute_ITYPE (value.signExtend 12) (r 0) rd .ADDI
  | .C_JR rs => execute_JALR 0 rs (r 0)
  | _ => pure (.Illegal_Instruction ())

def halfword (offset : Nat) : BitVec 16 := bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then halfword (offset + 2)
  else mappedBytes mapping (base + BitVec.ofNat 64 (offset+2)) 2

def patch (s : RAMMachine) (physical : Address) {n : Nat} (value : BitVec (8*n)) : RAMMachine :=
  (List.range n).foldl (fun m i =>
    patchRAM m (physical + BitVec.ofNat 64 i) (value.extractLsb' (8 * i) 8)) s

/-- Mapped RAM grant used by Sail's width-specific write path. -/
structure WriteGrant (s : RAMMachine) (address physical : Address) (n : Nat) : Prop where
  translated : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permitted : (mem_write_ea (.Physaddr physical) n (.Store .Data) .PBMT_PMA false false false).run s = .ok (.Ok ()) s
  written : ∀ v : BitVec (8*n),
    (mem_write_value (.Physaddr physical) n v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patch s physical v)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s

structure Context where
  entry : RAMMachine
  base : Address
  buffers : Buffers
  stack : Address
  target : Address
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  physicalOutput : Address
  physicalLength : Address

def read (s : RAMMachine) (a : Address) : BitVec 8 :=
  (s.mem[a.toNat]?).getD 0

structure Entry (c : Context) (family : Family) : Prop where
  platform : StableOrdinaryRAM c.entry c.mapping c.footprint c.scope
  buffers : EntryBuffers c.buffers c.base bytes.length
  pc : c.entry.regs.get? .PC = some c.base
  input : c.entry.regs.get? .x10 = some c.buffers.input
  output : c.entry.regs.get? .x11 = some c.buffers.output
  length : c.entry.regs.get? .x12 = some c.buffers.length
  sp : c.entry.regs.get? .x2 = some c.stack
  ra : c.entry.regs.get? .x1 = some c.target
  stack : c.stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access c.target 0 = 0#1
  codeExtent : c.base.toNat + bytes.length ≤ 2^64
  family : mappedBytes c.mapping c.buffers.input 8 = BitVec.ofNat 64 family.portableCode
  port : mappedBytes c.mapping (c.buffers.input + 8) 8 =
    (portAt c.mapping.byteAt c.buffers.input).zeroExtend 64
  misa : c.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.entry.regs.get? .senvcfg = some 0#64
  machine : c.entry.regs.get? .menvcfg = some 0#64
  privilege : c.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ m, c.entry.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  mode : ∃ m, (translationMode .User).run c.entry = .ok m c.entry
  alignedCode : ∀ off ∈ offsets, Sail.BitVec.access (c.base + BitVec.ofNat 64 off) 0 = 0#1
  fetchScope : ∀ off ∈ offsets, let p := c.base + BitVec.ofNat 64 off
    c.scope p 4 (.InstructionFetch ()) ∧ c.scope p 2 (.InstructionFetch ()) ∧
      c.scope (p + 2) 2 (.InstructionFetch ())
  image : ∀ off ∈ offsets, InitialFetchGranules c.mapping c.entry
    (c.base + BitVec.ofNat 64 off) (halfword off) (highHalf c.mapping c.base off)
  load : ∀ (off width : Nat), (off, width) ∈ [(0,8),(8,8),(16,4),(16,8),(24,8)] →
    let a := c.buffers.input + BitVec.ofNat 64 off
    c.scope a width (.Load .Data) ∧ OrdinaryRead c.mapping c.entry a width (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run c.entry =
        .ok (.Virtaddr a) c.entry
  stores : ∀ (t : RAMMachine), ProtectedFrame c.footprint c.entry t →
    (∀ (off width : Nat), (off, width) ∈ [(0,8),(8,8),(16,8),(24,8),(2,2),(0,2),(4,4)] →
      WriteGrant t (c.buffers.output + BitVec.ofNat 64 off)
        (c.physicalOutput + BitVec.ofNat 64 off) width) ∧
    WriteGrant t c.buffers.length c.physicalLength 8
  physicalDisjoint : Apart c.physicalOutput 32 c.physicalLength 8
  outputProtected : ∀ p, Within c.physicalOutput 32 p → ¬ c.footprint p.toNat
  lengthProtected : ∀ p, Within c.physicalLength 8 p → ¬ c.footprint p.toNat

def observeAt (base : Address) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  let rd (offset : Address) (size : Nat) : Option TraceEvent := do
    let p ← s.regs.get? .x10
    pure (pc, some (p+offset,size), none)
  let wr (p : Address) (size : Nat) := (pc, none, some (p,size))
  let off := (pc-base).toNat
  match off with
  | 16 => rd 8 8
  | 42 => rd 0 8
  | 56 => rd 16 4
  | 76 => rd 16 8
  | 78 => rd 24 8
  | 0 | 4 | 8 | 12 =>
    pure (wr ((← s.regs.get? .x11) + BitVec.ofNat 64 (2*off)) 8)
  | 38 => pure (wr ((← s.regs.get? .x11) + 2) 2)
  | 52 | 72 => pure (wr (← s.regs.get? .x11) 2)
  | 60 => pure (wr ((← s.regs.get? .x11) + 4) 4)
  | 80 => pure (wr ((← s.regs.get? .x11) + 8) 8)
  | 82 => pure (wr ((← s.regs.get? .x11) + 16) 8)
  | 64 | 86 => pure (wr (← s.regs.get? .x12) 8)
  | _ => pure (pc, none, none)

inductive Fetched (base : Address) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def expectedTrace (c : Context) (family : Family) : List TraceEvent :=
  let b := c.buffers
  let event (offset : Nat) (r w : Option (Address × Nat)) : TraceEvent :=
    (c.base + BitVec.ofNat 64 offset, r, w)
  let pure (offset : Nat) := event offset none none
  let read (offset : Nat) (ptr : Address) (n : Nat) := event offset (some (ptr,n)) none
  let write (offset : Nat) (ptr : Address) (n : Nat) := event offset none (some (ptr,n))
  [write 0 b.output 8, write 4 (b.output+8) 8, write 8 (b.output+16) 8, write 12 (b.output+24) 8,
   read 16 (b.input+8) 8, pure 20, pure 24, pure 28, pure 32, pure 34, write 38 (b.output+2) 2,
   read 42 b.input 8, pure 44, pure 46] ++
  match family with
  | .ipv4 => [pure 50, write 52 b.output 2, read 56 (b.input+16) 4, write 60 (b.output+4) 4,
              pure 62, write 64 b.length 8, pure 66, pure 68]
  | .ipv6 => [pure 70, write 72 b.output 2, read 76 (b.input+16) 8, read 78 (b.input+24) 8,
              write 80 (b.output+8) 8, write 82 (b.output+16) 8, pure 84, write 86 b.length 8,
              pure 88, pure 90]

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.target ∧ t.regs.get? .x10 = some status ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x13 →
      reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → t.regs.get? reg = c.entry.regs.get? reg

def PhysicalResult (c : Context) (family : Family) (t : RAMMachine) : Prop :=
  (∀ i : Fin 32, read t (c.physicalOutput + BitVec.ofNat 64 i.val) =
    ((expectedBytes .linux family c.buffers c.mapping.byteAt)[i.val]?.getD 0).toBitVec) ∧
  (∀ i : Fin 8, read t (c.physicalLength + BitVec.ofNat 64 i.val) = (lengthOutput family)[i].toBitVec) ∧
  (∀ p, ¬ Within c.physicalOutput 32 p → ¬ Within c.physicalLength 8 p → t.mem[p.toNat]? = c.entry.mem[p.toNat]?)

def Expected : Prop := ∀ c family, Entry c family →
  ∃ t, Fetched c.base c.entry (expectedTrace c family) t ∧ PhysicalResult c family t ∧ NormalReturn c t

end Quic.ShellSockaddr.RISCV64
