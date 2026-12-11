import Models.QuicEqualARM64
import Expected.QuicEqualReference

namespace Quic.Equal.ARM64
open Arm64

def DecodeExpected : Prop := words.map decode = instructions.map some

def getA (s : State) := s.readReg64 .x0
def getB (s : State) := s.readReg64 .x1
def getCount (s : State) := s.readReg64 .x2
def getOutput (s : State) := s.readReg64 .x3
def getAcc (s : State) := s.readReg64 .x4

def entryTrace (base : Address) (s : State) : List Event :=
  [(base, some (getCount s, 8), none), (site base 1, none, none)]

def iteration (base a b : Address) : List Event :=
  [(site base 2, none, none), (site base 3, some (a, 1), none),
   (site base 4, some (b, 1), none), (site base 5, none, none),
   (site base 6, none, none), (site base 7, none, none), (site base 8, none, none)]

def conclusion (base output : Address) : List Event :=
  [(site base 2, none, none), (site base 9, none, none), (site base 10, none, none),
   (site base 11, none, some (output, 8)), (site base 12, none, none),
   (site base 13, none, none), (site base 14, none, none), (site base 15, none, none),
   (site base 16, none, none)]

def loopTrace (base a b output : Address) : Nat → List Event
  | 0 => conclusion base output
  | count + 1 => iteration base a b ++ loopTrace base (address a 1) (address b 1) output count

def traceAt (base : Address) (s : State) : List Event :=
  entryTrace base s ++ loopTrace base (getA s) (getB s) (getOutput s) (s.mem.read64 (getCount s)).toNat

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  image : HasImage base s.mem
  countRead : s.mem.canRead (getCount s) 8 = true
  firstRead : ∀ i, i < (s.mem.read64 (getCount s)).toNat →
    s.mem.canRead (address (getA s) i) 1 = true
  secondRead : ∀ i, i < (s.mem.read64 (getCount s)).toNat →
    s.mem.canRead (address (getB s) i) 1 = true
  outputWrite : s.mem.canWrite (getOutput s) 8 = true
  imageApart : ∀ i, i < 8 → ∀ j, j < 68 → address (getOutput s) i ≠ address base j

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, 6 < i.toNat → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def Scrubbed (s : State) : Prop :=
  getAcc s = 0 ∧ s.readReg64 .x5 = 0 ∧ s.readReg64 (.gpr 6) = 0 ∧
    s.pstate = ⟨false, true, true, false⟩

def CallExpected : Prop :=
  ∀ base s, Entry base s → ∃ out, Executes base (traceAt base s) s out ∧
    (traceAt base s).length = 7 * (s.mem.read64 (getCount s)).toNat + 11 ∧
    out.pc = s.readReg64 .lr ∧ out.status = .Running ∧
    getA out = (reference s.mem.read8 (getA s) (getB s) (s.mem.read64 (getCount s)).toNat).1 ∧
    getB out = address (getB s) (s.mem.read64 (getCount s)).toNat ∧
    getCount out = 0 ∧ getOutput out = getOutput s ∧
    out.mem = s.mem.write64 (getOutput s)
      (reference s.mem.read8 (getA s) (getB s) (s.mem.read64 (getCount s)).toNat).2 ∧
    Frame s out ∧ Scrubbed out

end Quic.Equal.ARM64
