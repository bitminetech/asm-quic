import Arm64.Trusted.ISA.Semantics

namespace Quic.StreamRef.ARM64

open Arm64

abbrev Word := BitVec 64
abbrev g (i : BitVec 5) : Reg := .gpr i
abbrev reg (s : State) (i : BitVec 5) : Word := s.readReg64 (g i)

def words : List (BitVec 32) :=
  [0xf9401864, 0x91010065, 0x8b0410a5, 0x39400006, 0x79400027, 0xb9400048,
   0xaa0740c6, 0xaa0880c6, 0xf90000a6, 0xf90004bf, 0x91000484, 0xf9001864,
   0xd2800000, 0xd65f03c0]

def body : List Instr :=
  [.ldr .W64 .X64 false (g 4) (.Offset (g 3) 48),
   .addSubImm .W64 .ADD (g 5) (g 3) 64 false,
   .addSubShift .W64 .ADD (g 5) (g 5) (g 4) .LSL 4,
   .ldr .W32 .B8 false (g 6) (.Offset (g 0) 0),
   .ldr .W32 .H16 false (g 7) (.Offset (g 1) 0),
   .ldr .W32 .W32 false (g 8) (.Offset (g 2) 0),
   .logicalShift .W64 .ORR (g 6) (g 6) (g 7) .LSL 16,
   .logicalShift .W64 .ORR (g 6) (g 6) (g 8) .LSL 32,
   .str .X64 (g 6) (.Offset (g 5) 0),
   .str .X64 .xzr (.Offset (g 5) 8),
   .addSubImm .W64 .ADD (g 4) (g 4) 1 false,
   .str .X64 (g 4) (.Offset (g 3) 48),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30)]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

def executePrefix (base : Word) (s : State) (n : Nat) : State :=
  (body.take n).foldl (fun state inst => (program base).evalInst inst state) s

inductive Retired (prog : Program) : Nat → State → State → Prop where
  | zero (s : State) : Retired prog 0 s s
  | next {n : Nat} {s t u : State} : Step prog s t → Retired prog n t u →
      Retired prog (n + 1) s u

def kindPtr (s : State) := reg s 0
def generationPtr (s : State) := reg s 1
def slotPtr (s : State) := reg s 2
def packet (s : State) := reg s 3
def used (s : State) : Word := s.mem.read64 (packet s + 48)
def targetSlot (s : State) : Word := packet s + 64 + (used s <<< 4)
def kind (s : State) : Word := s.mem.read64 (kindPtr s)
def generation (s : State) : BitVec 32 := s.mem.read32 (generationPtr s)
def slot (s : State) : Word := s.mem.read64 (slotPtr s)
def lo (s : State) : Word :=
  ((s.mem.read8 (kindPtr s)).zeroExtend 64 |||
   ((s.mem.read16 (generationPtr s)).zeroExtend 64 <<< 16)) |||
   ((s.mem.read32 (slotPtr s)).zeroExtend 64 <<< 32)
def hi (_ : State) : Word := 0

def afterLow (s : State) : Memory := s.mem.write64 (targetSlot s) (lo s)
def afterHigh (s : State) : Memory := (afterLow s).write64 (targetSlot s + 8) (hi s)
def afterCount (s : State) : Memory := (afterHigh s).write64 (packet s + 48) (used s + 1)

structure Access (s : State) : Prop where
  readCount : s.mem.canRead (packet s + 48) 8 = true
  readKind : s.mem.canRead (kindPtr s) 1 = true
  readGeneration : s.mem.canRead (generationPtr s) 2 = true
  readSlot : s.mem.canRead (slotPtr s) 4 = true
  writeLo : s.mem.canWrite (targetSlot s) 8 = true
  writeHi : s.mem.canWrite (targetSlot s + 8) 8 = true
  writeCount : s.mem.canWrite (packet s + 48) 8 = true

abbrev Event := Word × Option (Word × Nat) × Option (Word × Nat)

def observe (s : State) (ins : Instr) : Event :=
  (s.pc,
    match ins with
    | .ldr _ width _ _ (.Offset (.gpr r) off) => some (reg s r + off, width.bytes)
    | _ => none,
    match ins with
    | .str .X64 _ (.Offset (.gpr r) off) => some (reg s r + off, 8)
    | _ => none)

def trace (base : Word) (s : State) : List Event :=
  (List.range 14).map (fun i => observe (executePrefix base s i) body[i]!)

def publicTrace (base : Word) (s : State) : List Event :=
  [(base, some (packet s + 48, 8), none), (base + 4, none, none),
   (base + 8, none, none), (base + 12, some (kindPtr s, 1), none),
   (base + 16, some (generationPtr s, 2), none), (base + 20, some (slotPtr s, 4), none),
   (base + 24, none, none), (base + 28, none, none),
   (base + 32, none, some (targetSlot s, 8)), (base + 36, none, some (targetSlot s + 8, 8)),
   (base + 40, none, none), (base + 44, none, some (packet s + 48, 8)),
   (base + 48, none, none), (base + 52, none, none)]

def ambient (s : State) : State := {s with regs := RegFile.empty, pc := 0, mem := Memory.empty}

end Quic.StreamRef.ARM64
