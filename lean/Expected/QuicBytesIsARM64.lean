import Expected.QuicEqualARM64
import Reference.QuicBytesIs

namespace Quic.BytesIs.ARM64

open Arm64
abbrev Word := BitVec 64
abbrev Event := Equal.ARM64.Event

def words (jump : BitVec 32) : List (BitVec 32) :=
  [0xf9400025, 0xf9400066, 0xeb0600bf, 0x540000c1, 0xaa0103e5, 0xaa0203e1,
   0xaa0503e2, 0xaa0403e3, jump, 0xf900009f, 0xd2800000, 0xd65f03c0]

def program (base : Word) (jump : BitVec 32) : Program := Program.ofWords base (words jump)

def site (base : Word) (index : Nat) : Word := base + BitVec.ofNat 64 (4 * index)

def HasImage (base : Word) (jump : BitVec 32) (m : Memory) : Prop :=
  ∀ index : Fin 12,
    let pc := site base index.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧
      m.read32 pc = (words jump)[index.val]'(by simpa [words] using index.isLt)

structure Entry (base : Word) (jump : BitVec 32) (delta : Word) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  image : HasImage base jump s.mem
  jumpDecode : decode jump = some (.b delta)
  firstRead : s.mem.canRead (s.readReg64 .x1) 8 = true
  secondRead : s.mem.canRead (s.readReg64 .x3) 8 = true
  outputWrite : s.mem.canWrite (s.readReg64 .x4) 8 = true
  outputApart : ∀ i, i < 8 → ∀ j, j < 48 →
    s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

inductive Executes (base : Word) (jump : BitVec 32) :
    List Event → State → State → Prop where
  | stop (s : State) : Executes base jump [] s s
  | next {events : List Event} {s t : State} {inst : Instr}
      (live : s.status = .Running)
      (loaded : (program base jump).fetchMem s.mem s.pc = some inst)
      (tail : Executes base jump events ((program base jump).evalInst inst s) t) :
      Executes base jump (Equal.ARM64.observation inst s :: events) s t

def count (s : State) := s.mem.read64 (s.readReg64 .x1)
def extent (s : State) := s.mem.read64 (s.readReg64 .x3)
def tailPC (base delta : Word) := site base 8 + delta

def prefixTrace (base : Word) (s : State) : List Event :=
  [(base, some (s.readReg64 .x1, 8), none), (site base 1, some (s.readReg64 .x3, 8), none),
   (site base 2, none, none), (site base 3, none, none)]

def takeTailTrace (base : Word) : List Event :=
  [4, 5, 6, 7, 8].map fun i => (site base i, none, none)

def returnTrace (base : Word) (s : State) : List Event :=
  [(site base 9, none, some (s.readReg64 .x4, 8)),
   (site base 10, none, none), (site base 11, none, none)]

def PrefixExpected : Prop :=
  ∀ base jump delta s, Entry base jump delta s →
    if count s = extent s then
      ∃ t, Executes base jump (prefixTrace base s ++ takeTailTrace base) s t ∧
        t.pc = tailPC base delta ∧ t.status = .Running ∧ t.mem = s.mem ∧
        t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x2 ∧
        t.readReg64 .x2 = s.readReg64 .x1 ∧ t.readReg64 .x3 = s.readReg64 .x4 ∧
        Equal.ARM64.Frame s t
    else
      ∃ t, Executes base jump (prefixTrace base s ++ returnTrace base s) s t ∧
        t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
        t.mem = s.mem.write64 (s.readReg64 .x4) 0 ∧ Equal.ARM64.Frame s t

end Quic.BytesIs.ARM64
