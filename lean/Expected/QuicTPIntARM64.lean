import Arm64.Trusted.ISA.Semantics
import Expected.QuicTPIntLinked

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb,
   0xd10143ff, 0xf9400014, 0xf9400033, 0xf9400055, 0xaa0303f6, 0xaa0103e0, 0x910063e1,
   0x97ffeb16, 0xaa1403e1, 0x910003e0, 0xf90013e1, 0xd2800102, 0xf90017e2, 0xf90023e0,
   0x910083e0, 0x9100a3e1, 0x9100c3e2, 0x97ffeb20, 0xb4000040, 0xd4200000, 0xf94023e0,
   0x9100e3e1, 0xf9401be2, 0x8b020003, 0x38401424, 0x38001404, 0xeb03001f, 0x54ffffa1,
   0xf9400fe1, 0xf90013e1, 0xd2800102, 0xf90017e2, 0xf90023e0, 0x910083e0, 0x9100a3e1,
   0x9100c3e2, 0x97ffeb0d, 0xb4000040, 0xd4200000, 0xf94023e0, 0x9100e3e1, 0xf9401be2,
   0x8b020003, 0x38401424, 0x38001404, 0xeb03001f, 0x54ffffa1, 0xaa1303e1, 0xf90013e1,
   0xd2800102, 0xf90017e2, 0xf90023e0, 0x910083e0, 0x9100a3e1, 0x9100c3e2, 0x97ffeafa,
   0xb4000040, 0xd4200000, 0xf94023e0, 0x9100e3e1, 0xf9401be2, 0x8b020003, 0x38401424,
   0x38001404, 0xeb03001f, 0x54ffffa1, 0x910003e1, 0xcb010002, 0xd2800020, 0xeb0202bf,
   0x540001e3, 0xf90002c2, 0x910022c0, 0xf100205f, 0x540000a3, 0xf8408423, 0xf8008403,
   0xd1002042, 0x17fffffb, 0xb40000a2, 0x38401423, 0x38001403, 0xd1000442, 0x17fffffc,
   0xd2800000, 0x910143ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3,
   0xa8c67bfd, 0xd65f03c0]

def addr (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

def program (base : Word) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := addr base i
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[i.val]

/-- Required read, write and control observations for a fetched wrapper instruction. -/
structure Observation where
  pc : Word
  reads : List (Word × Nat) := []
  writes : List (Word × Nat) := []

def observe (s : State) (i : Instr) : Observation :=
  let address : AddrMode → Word
    | .Offset base off | .PreIndex base off => s.readReg64 base + off
    | .PostIndex base _ => s.readReg64 base
    | _ => 0
  match i with
  | .stp .W64 _ _ mem => ⟨s.pc, [], [(address mem, 16)]⟩
  | .ldp .W64 _ _ _ mem => ⟨s.pc, [(address mem, 16)], []⟩
  | .ldr _ .X64 _ _ mem => ⟨s.pc, [(address mem, 8)], []⟩
  | .ldr _ .B8 _ _ mem => ⟨s.pc, [(address mem, 1)], []⟩
  | .str .X64 _ mem => ⟨s.pc, [], [(address mem, 8)]⟩
  | .str .B8 _ mem => ⟨s.pc, [], [(address mem, 1)]⟩
  | _ => ⟨s.pc, [], []⟩

/-- Wrapper execution segments, split at each separately proved callee. -/
inductive Fetched (base : Word) : State → List Observation → State → Prop where
  | done (s : State) : Fetched base s [] s
  | next {s t : State} {i : Instr} {trace : List Observation}
      (running : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some i)
      (remaining : Fetched base ((program base).evalInst i s) trace t) :
      Fetched base s (observe s i :: trace) t

def callOffsets : List (Nat × Word) :=
  [(14, -0x53a8), (24, -0x5380), (43, -0x53cc), (62, -0x5418)]

def FetchExpected : Prop :=
  (words.map Arm64.decode).all Option.isSome = true ∧
  (∀ base m (i : Fin words.length), HasImage base m →
    (program base).fetchMem m (addr base i) = Arm64.decode words[i.val]) ∧
  callOffsets.map (fun (i, _) => Arm64.decode words[i]!) =
    callOffsets.map (fun (_, disp) => some (.bl disp))

end Quic.TPInt.ARM64
