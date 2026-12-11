import Arm64.Trusted.ISA.Semantics

namespace Quic.RecordGone.ARM64

open Arm64

/-- Exact linked words, identical in all three ARM64 runners at 8cf85f8. -/
def words : List (BitVec 32) :=
  [0xa9b97bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xaa0003fb, 0xa9405033, 0xf9400835, 0x8b130373, 0x8b140374,
   0xf9400a96, 0x9267fac9, 0xf9000a89, 0xd358fed7, 0x92401ef7, 0xf27e02ff,
   0x540000c0, 0x92403ec9, 0xf9445a6a, 0xeb09014a, 0x9a8a33ea, 0xf9045a6a,
   0xf27f02ff, 0x54000180, 0xd3505ec1, 0xf90033e1, 0x910183e0, 0x9101a3e1,
   0x97fffd8e, 0xf94037e0, 0x8b000260, 0xf940f409, 0xf1000529, 0x9a8933e9,
   0xf900f409, 0xd3609ed8, 0x91006299, 0xb4000158, 0xaa1903e0, 0xd3505ec1,
   0xb4000075, 0x94000061, 0x14000002, 0x94000083, 0x91004339, 0xd1000718,
   0x17fffff7, 0xd2800000, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c77bfd, 0xd65f03c0]

private def g (r : BitVec 5) : Reg := .gpr r

private def load (d : BitVec 5) (b : Reg) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (g d) (.Offset b off)

private def store (d b : Reg) (off : BitVec 64) : Instr := .str .X64 d (.Offset b off)

private def add (d a b : BitVec 5) (op : AddSubOp := .ADD) : Instr :=
  .addSubShift .W64 op (g d) (g a) (g b) .LSL 0

private def immediate (d : BitVec 5) (a : Reg) (i : BitVec 12) (op : AddSubOp := .ADD) : Instr :=
  .addSubImm .W64 op (g d) a i false

private def extract (d s : BitVec 5) (low high : Nat) : Instr :=
  .bitfield .W64 .UBFM (g d) (g s) low high

private def takeOrZero (d : BitVec 5) : Instr :=
  .condSelect .W64 .CSEL (g d) .xzr (g d) .CC

private def move (d s : BitVec 5) : Instr := .logicalShift .W64 .ORR (g d) .xzr (g s) .LSL 0

private def save (a b : BitVec 5) (offset : BitVec 64) : Instr :=
  .stp .W64 (g a) (g b) (.Offset .sp offset)

private def restore (a b : BitVec 5) (offset : BitVec 64) : Instr :=
  .ldp .W64 false (g a) (g b) (.Offset .sp offset)

def instructions : List Instr :=
  [.stp .W64 (g 29) (g 30) (.PreIndex .sp (-112)), immediate 29 .sp 0,
   save 19 20 16, save 21 22 32, save 23 24 48, save 25 26 64, save 27 28 80,
   move 27 0, .ldp .W64 false (g 19) (g 20) (.Offset (g 1) 0), load 21 (g 1) 16,
   add 19 27 19, add 20 27 20, load 22 (g 20) 16,
   .logicalImm .W64 .AND (g 9) (g 22) 0xfffffffffeffffff, store (g 9) (g 20) 16,
   extract 23 22 24 63, .logicalImm .W64 .AND (g 23) (g 23) 255,
   .logicalImm .W64 .ANDS .xzr (g 23) 4, .bCond .EQ 24,
   .logicalImm .W64 .AND (g 9) (g 22) 65535, load 10 (g 19) 2224,
   add 10 10 9 .SUBS, takeOrZero 10, store (g 10) (g 19) 2224,
   .logicalImm .W64 .ANDS .xzr (g 23) 2, .bCond .EQ 48, extract 1 22 16 23,
   store (g 1) .sp 96, immediate 0 .sp 96, immediate 1 .sp 104, .bl (-2504),
   load 0 .sp 104, add 0 19 0, load 9 (g 0) 488, immediate 9 (g 9) 1 .SUBS,
   takeOrZero 9, store (g 9) (g 0) 488,
   extract 24 22 32 39, immediate 25 (g 20) 24, .cbz .W64 false (g 24) 40,
   move 0 25, extract 1 22 16 23, .cbz .W64 false (g 21) 12,
   .bl 388, .b 8, .bl 524, immediate 25 (g 25) 16, immediate 24 (g 24) 1 .SUB, .b (-36),
   .moveWide .W64 .MOVZ (g 0) 0 0, restore 27 28 80, restore 25 26 64,
   restore 23 24 48, restore 21 22 32, restore 19 20 16,
   .ldp .W64 false (g 29) (g 30) (.PostIndex .sp 112), .ret (g 30)]

def DecodeExpected : Prop := words.map decode = instructions.map some

def program (base : BitVec 64) : Program := Program.ofWords base words

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

/-- The linked clear/store block begins after loading the record word to x22. -/
def ClearExpected : Prop :=
  ∀ (base : BitVec 64) (s : State), HasImage base s.mem → s.status = .Running →
    s.pc = base + 52 →
    let r := s.readReg64 (.gpr 20) + 16
    let packedInfo := s.readReg64 (.gpr 22)
    s.mem.read64 r = packedInfo → s.mem.canWrite r 8 = true →
    ∃ (first second : Instr) (middle last : State),
      (program base).fetchMem s.mem s.pc = some first ∧
      (program base).evalInst first s = middle ∧ middle.status = .Running ∧
      (program base).fetchMem middle.mem middle.pc = some second ∧
      (program base).evalInst second middle = last ∧ last.status = .Running ∧
      last.pc = base + 60 ∧
      last.mem = s.mem.write64 r (packedInfo &&& 0xfffffffffeffffff)

end Quic.RecordGone.ARM64
