import Models.RISCV64Resident
import Models.RISCV64WordRAM
import EthLib.Cryptography.Hash.Sha256

noncomputable section

/-! Site descriptions adapted from asm-discv5 Discv5BucketRISCV64. -/
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def shaCommit : String := "6df4597fa0c3584d5eef4f89cbc647797316853d"

inductive Encoding where
  | compressed (w : BitVec 16)
  | base (w : BitVec 32)

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed w => .F_RVC w
  | .base w => .F_Base w

def Encoding.decode : Encoding → SailM instruction
  | .compressed w => encdec_compressed_backwards w
  | .base w => encdec_backwards w

structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction
  scalar : instruction

/-- The linked JAL encodings of the Linux checkpoints and the current runner. -/
inductive LinkProfile where
  | priorLinux
  | linux
  | current

def jalOffset : LinkProfile → BitVec 21
  | .priorLinux => 0x7b5c
  | .linux => 0x7b7c
  | .current => 0xb96c

def jalWord : LinkProfile → BitVec 32
  | .priorLinux => 0x35d070ef
  | .linux => 0x37d070ef
  | .current => 0x16d0b0ef

def jalBytes : LinkProfile → List UInt8
  | .priorLinux => [0xef, 0x70, 0xd0, 0x35]
  | .linux => [0xef, 0x70, 0xd0, 0x37]
  | .current => [0xef, 0xb0, 0xd0, 0x16]

def image (profile : LinkProfile) : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0,
   0x52, 0xf4, 0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8,
   0xea, 0xec, 0xee, 0xf0, 0x93, 0x05, 0x85, 0x26, 0x13, 0x05, 0x05, 0x2c] ++ jalBytes profile ++
  [0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69,
   0x82, 0x79, 0x22, 0x7a, 0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c,
   0xc6, 0x6c, 0x66, 0x6d, 0x86, 0x7d, 0x65, 0x61, 0x82, 0x80,
   0x13, 0, 0, 0, 0x13, 0, 0, 0, 1, 0]

private abbrev r : BitVec 5 → regidx := .Regidx

def storeSite (pc : Nat) (word : BitVec 16) (slot : BitVec 6) (register : regidx) : Site :=
  ⟨pc, .compressed word, .C_SDSP (slot, register), .STORE ((slot.zeroExtend 12) <<< 3, register, r 2, 8)⟩

def loadSite (pc : Nat) (word : BitVec 16) (slot : BitVec 6) (register : regidx) : Site :=
  ⟨pc, .compressed word, .C_LDSP (slot, register), .LOAD ((slot.zeroExtend 12) <<< 3, r 2, register, false, 8)⟩

def sites (profile : LinkProfile) : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   ⟨28, .base 0x26850593, .ITYPE (616, r 10, r 11, .ADDI), .ITYPE (616, r 10, r 11, .ADDI)⟩,
   ⟨32, .base 0x2c050513, .ITYPE (704, r 10, r 10, .ADDI), .ITYPE (704, r 10, r 10, .ADDI)⟩,
   ⟨36, .base (jalWord profile), .JAL (jalOffset profile, r 1), .JAL (jalOffset profile, r 1)⟩,
   loadSite 40 0x6082 0 (r 1), loadSite 42 0x6422 1 (r 8), loadSite 44 0x64c2 2 (r 9),
   loadSite 46 0x6962 3 (r 18), loadSite 48 0x7982 4 (r 19), loadSite 50 0x7a22 5 (r 20),
   loadSite 52 0x7ac2 6 (r 21), loadSite 54 0x7b62 7 (r 22), loadSite 56 0x6b86 8 (r 23),
   loadSite 58 0x6c26 9 (r 24), loadSite 60 0x6cc6 10 (r 25), loadSite 62 0x6d66 11 (r 26),
   loadSite 64 0x7d86 12 (r 27),
   ⟨66, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨68, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADDI16SP value => some (execute_C_ADDI16SP value)
  | .C_SDSP (offset, register) => some (execute_C_SDSP offset register)
  | .C_LDSP (offset, register) => some (execute_C_LDSP offset register)
  | .C_JR register => some (execute_C_JR register)
  | _ => none

def scalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def execute (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | some (.ExecuteAs i) => scalar i
  | _ => scalar instr

/-- Direct composition of pinned Sail fetch, decode, and retirement at the
recorded caller sites. -/
inductive Replay (profile : LinkProfile) (base : Address) : RAMMachine → Nat → RAMMachine → Prop where
  | done (s) : Replay profile base s 0 s
  | step {s t u : RAMMachine} {n : Nat} (site : Site) (member : site ∈ sites profile)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded execute site.encoding.width site.instr).run s = .ok true t)
      (tail : Replay profile base t n u) : Replay profile base s (n+1) u

def target (profile : LinkProfile) (base : Address) : Address := base + 36 + (jalOffset profile).signExtend 64

structure Placement where
  physical : Address → Address
  executable : Address → Prop
  readable : Address → Prop
  writable : Address → Prop

def view (placement : Placement) (s : RAMMachine) : LinuxMapping :=
  ⟨fun address => (s.mem[(placement.physical address).toNat]?).getD 0,
    placement.executable, placement.readable⟩

def stackPointer (s : RAMMachine) : Address := (s.regs.get? .x2).getD 0
def tlsPointer (s : RAMMachine) : Address := (s.regs.get? .x10).getD 0
def link (s : RAMMachine) : Address := (s.regs.get? .x1).getD 0
def frameBase (s : RAMMachine) : Address := stackPointer s - 112
def slotAddress (s : RAMMachine) (n : Nat) : Address := frameBase s + BitVec.ofNat 64 (8*n)

def savedGpr (s : RAMMachine) : Nat → Option Address
  | 0 => s.regs.get? .x1
  | 1 => s.regs.get? .x8
  | 2 => s.regs.get? .x9
  | 3 => s.regs.get? .x18
  | 4 => s.regs.get? .x19
  | 5 => s.regs.get? .x20
  | 6 => s.regs.get? .x21
  | 7 => s.regs.get? .x22
  | 8 => s.regs.get? .x23
  | 9 => s.regs.get? .x24
  | 10 => s.regs.get? .x25
  | 11 => s.regs.get? .x26
  | 12 => s.regs.get? .x27
  | _ => none

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x8 | .x9
  | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17
  | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27
  | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Kept (s t : RAMMachine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  nondeterminism : t.choiceState = s.choiceState
  retains : RetainsRAM s t

def owns (p : Placement) (addr : Address) (n : Nat) (i : Nat) : Prop :=
  ∃ j < n, (p.physical (addr + BitVec.ofNat 64 j)).toNat = i

def callerWrites (p : Placement) (s : RAMMachine) : Nat → Prop :=
  owns p (frameBase s) 112

def calleeWrites (p : Placement) (s : RAMMachine) : Nat → Prop := fun i =>
  owns p (stackPointer s - 480) 480 i ∨ owns p ((s.regs.get? .x11).getD 0) 32 i

def allowedWrites (p : Placement) (s : RAMMachine) : Nat → Prop := fun i =>
  callerWrites p s i ∨ owns p (stackPointer s - 592) 480 i ∨ owns p (tlsPointer s + 616) 32 i

def Frame (s t : RAMMachine) (writes : Nat → Prop) : Prop :=
  Kept s t ∧ ∀ i, ¬ writes i → t.mem[i]? = s.mem[i]?

def dataBytes (p : Placement) (s : RAMMachine) (addr : Address) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec ((view p s).byteAt (addr + BitVec.ofNat 64 i)))

def digest (p : Placement) (s : RAMMachine) (input : Address) : Vector UInt8 32 :=
  let length := (mappedBytes (view p s) (input + 16) 8).toNat
  EthLib.Cryptography.Hash.Sha256.hash32 (dataBytes p s (input + 24) length).toByteArray

def TlsLayout (p : Placement) (s : RAMMachine) (input output : Address) : Prop :=
  input.toNat % 8 = 0 ∧ output.toNat % 8 = 0 ∧ input.toNat + 7464 ≤ 2^64 ∧
  output.toNat + 32 ≤ 2^64 ∧ (output.toNat + 32 ≤ input.toNat ∨ input.toNat + 7464 ≤ output.toNat) ∧
  mappedBytes (view p s) input 8 = 7464 ∧ mappedBytes (view p s) (input + 8) 8 = 24 ∧
  (mappedBytes (view p s) (input + 16) 8).toNat ≤ 7440 ∧
  (∀ i < 7464, p.readable (input + BitVec.ofNat 64 i)) ∧
  (∀ i < 32, p.writable (output + BitVec.ofNat 64 i))

def ShaEntry (p : Placement) (s : RAMMachine) : Prop :=
  ∃ input output, s.regs.get? .x10 = some input ∧ s.regs.get? .x11 = some output ∧
    TlsLayout p s input output ∧ s.regs.get? .x2 = some (stackPointer s) ∧
    (stackPointer s).toNat % 16 = 0 ∧ 480 ≤ (stackPointer s).toNat ∧
    (∀ i < 480, p.readable (stackPointer s - 480 + BitVec.ofNat 64 i) ∧
      p.writable (stackPointer s - 480 + BitVec.ofNat 64 i)) ∧
    (∀ i < 7464, ¬ calleeWrites p s (p.physical (input + BitVec.ofNat 64 i)).toNat) ∧
    (∀ i < 32, ¬ owns p (stackPointer s - 480) 480 (p.physical (output + BitVec.ofNat 64 i)).toNat)

def ShaReturn (p : Placement) (s t : RAMMachine) : Prop :=
  t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
  t.regs.get? .x10 = some 0 ∧ (∀ i, 0 < i → i < 13 → savedGpr t i = savedGpr s i) ∧
  dataBytes p t ((s.regs.get? .x11).getD 0) 32 = (digest p s (tlsPointer s)).toList ∧
  Frame s t (calleeWrites p s)

/-- Assumption for the linked SHA-256 callee at shaCommit. Its frame uses
480 bytes beneath the aligned stack pointer passed in x2. -/
def ShaContract (p : Placement) (run : RAMMachine → RAMMachine → Prop) (profile : LinkProfile) (base : Address) : Prop :=
  ∀ s, s.regs.get? .PC = some (target profile base) → ShaEntry p s → ∃ t, run s t ∧ ShaReturn p s t

end Quic.TlsHash.RISCV64
