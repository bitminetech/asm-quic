import Arm64.Trusted.ISA.Semantics

namespace Quic.AddRef.ARM64

open Arm64

abbrev Word := BitVec 64
abbrev g (i : BitVec 5) : Reg := .gpr i
abbrev reg (s : State) (i : BitVec 5) : Word := s.readReg64 (g i)

def words : List (BitVec 32) :=
  [0xf9401802, 0x91010003, 0x8b021063, 0xf9400024, 0xf9400425, 0xf9000064,
   0xf9000465, 0x91000442, 0xf9001802, 0xd2800000, 0xd65f03c0]

def body : List Instr :=
  [.ldr .W64 .X64 false (g 2) (.Offset (g 0) 48),
   .addSubImm .W64 .ADD (g 3) (g 0) 64 false,
   .addSubShift .W64 .ADD (g 3) (g 3) (g 2) .LSL 4,
   .ldr .W64 .X64 false (g 4) (.Offset (g 1) 0),
   .ldr .W64 .X64 false (g 5) (.Offset (g 1) 8),
   .str .X64 (g 4) (.Offset (g 3) 0),
   .str .X64 (g 5) (.Offset (g 3) 8),
   .addSubImm .W64 .ADD (g 2) (g 2) 1 false,
   .str .X64 (g 2) (.Offset (g 0) 48),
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

def packet (s : State) : Word := reg s 0
def input (s : State) : Word := reg s 1
def used (s : State) : Word := s.mem.read64 (packet s + 48)
def targetSlot (s : State) : Word := packet s + 64 + (used s <<< 4)
def lo (s : State) : Word := s.mem.read64 (input s)
def hi (s : State) : Word := s.mem.read64 (input s + 8)

def afterLow (s : State) : Memory := s.mem.write64 (targetSlot s) (lo s)
def afterHigh (s : State) : Memory := (afterLow s).write64 (targetSlot s + 8) (hi s)
def afterCount (s : State) : Memory := (afterHigh s).write64 (packet s + 48) (used s + 1)

structure Access (s : State) : Prop where
  readCount : s.mem.canRead (packet s + 48) 8 = true
  readLo : s.mem.canRead (input s) 8 = true
  readHi : s.mem.canRead (input s + 8) 8 = true
  writeLo : s.mem.canWrite (targetSlot s) 8 = true
  writeHi : s.mem.canWrite (targetSlot s + 8) 8 = true
  writeCount : s.mem.canWrite (packet s + 48) 8 = true

abbrev Event := Word × Option (Word × Nat) × Option (Word × Nat)

def observe (s : State) (ins : Instr) : Event :=
  (s.pc,
    match ins with
    | .ldr _ .X64 _ _ (.Offset (.gpr r) off) => some (reg s r + off, 8)
    | _ => none,
    match ins with
    | .str .X64 _ (.Offset (.gpr r) off) => some (reg s r + off, 8)
    | _ => none)

def trace (base : Word) (s : State) : List Event :=
  (List.range 11).map (fun i => observe (executePrefix base s i) body[i]!)

def publicTrace (base : Word) (s : State) : List Event :=
  [(base, some (packet s + 48, 8), none), (base + 4, none, none),
   (base + 8, none, none), (base + 12, some (input s, 8), none),
   (base + 16, some (input s + 8, 8), none), (base + 20, none, some (targetSlot s, 8)),
   (base + 24, none, some (targetSlot s + 8, 8)), (base + 28, none, none),
   (base + 32, none, some (packet s + 48, 8)), (base + 36, none, none),
   (base + 40, none, none)]

def ambient (s : State) : State := {s with regs := RegFile.empty, pc := 0, mem := Memory.empty}

end Quic.AddRef.ARM64
