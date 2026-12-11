import Expected.QuicEqualARM64
import Reference.QuicCidIs

namespace Quic.CidIs.ARM64

open Arm64
abbrev Word := BitVec 64
abbrev Event := Equal.ARM64.Event

def words (jump : BitVec 32) : List (BitVec 32) :=
  [0xf9400025, 0xf9400046, 0xeb0600bf, 0x540000e1, 0xf10050bf, 0x540000a8,
   0xaa0103e5, 0x91002041, 0xaa0503e2, jump, 0xf900007f, 0xd2800000, 0xd65f03c0]

def program (base : Word) (jump : BitVec 32) : Program := Program.ofWords base (words jump)

def site (base : Word) (index : Nat) : Word := base + BitVec.ofNat 64 (4 * index)

def HasImage (base : Word) (jump : BitVec 32) (m : Memory) : Prop :=
  ∀ index : Fin 13,
    let pc := site base index.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧
      m.read32 pc = (words jump)[index.val]'(by simpa [words] using index.isLt)

structure Entry (base : Word) (jump : BitVec 32) (delta : Word) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  image : HasImage base jump s.mem
  jumpDecode : decode jump = some (.b delta)
  firstRead : s.mem.canRead (s.readReg64 .x1) 8 = true
  secondRead : s.mem.canRead (s.readReg64 .x2) 8 = true
  outputWrite : s.mem.canWrite (s.readReg64 .x3) 8 = true
  outputApart : ∀ i, i < 8 → ∀ j, j < 52 →
    s.readReg64 .x3 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

inductive Executes (base : Word) (jump : BitVec 32) :
    List Event → State → State → Prop where
  | stop (s : State) : Executes base jump [] s s
  | next {events : List Event} {s t : State} {inst : Instr}
      (live : s.status = .Running)
      (loaded : (program base jump).fetchMem s.mem s.pc = some inst)
      (tail : Executes base jump events ((program base jump).evalInst inst s) t) :
      Executes base jump (Equal.ARM64.observation inst s :: events) s t

def count (s : State) := s.mem.read64 (s.readReg64 .x1)
def extent (s : State) := s.mem.read64 (s.readReg64 .x2)
def payload (s : State) := Equal.address (s.readReg64 .x2) payloadOffset
def compares (s : State) : Prop := count s = extent s ∧ (count s).toNat ≤ CidPut.wireLimit
instance (s : State) : Decidable (compares s) := inferInstanceAs (Decidable (_ ∧ _))
def spanCount (s : State) : Nat := if compares s then (count s).toNat else 0
def tailPC (base delta : Word) := site base 9 + delta

def prefixTrace (base : Word) (s : State) : List Event :=
  [(base, some (s.readReg64 .x1, 8), none), (site base 1, some (s.readReg64 .x2, 8), none),
   (site base 2, none, none), (site base 3, none, none)]

def boundTrace (base : Word) (s : State) : List Event :=
  if count s = extent s then [(site base 4, none, none), (site base 5, none, none)] else []

def takeTailTrace (base : Word) : List Event :=
  [6, 7, 8, 9].map fun i => (site base i, none, none)

def returnTrace (base : Word) (s : State) : List Event :=
  [(site base 10, none, some (s.readReg64 .x3, 8)),
   (site base 11, none, none), (site base 12, none, none)]

def PrefixExpected : Prop :=
  ∀ base jump delta s, Entry base jump delta s →
    if compares s then
      ∃ t, Executes base jump ((prefixTrace base s ++ boundTrace base s) ++ takeTailTrace base) s t ∧
        t.pc = tailPC base delta ∧ t.status = .Running ∧ t.mem = s.mem ∧
        t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = payload s ∧
        t.readReg64 .x2 = s.readReg64 .x1 ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
        Equal.ARM64.Frame s t
    else
      ∃ t, Executes base jump ((prefixTrace base s ++ boundTrace base s) ++ returnTrace base s) s t ∧
        t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
        t.mem = s.mem.write64 (s.readReg64 .x3) 0 ∧ Equal.ARM64.Frame s t

end Quic.CidIs.ARM64
