import Expected.QuicSendVNLinked
import Expected.QuicRandomARM64Entry

namespace Quic.SendVN.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

abbrev reg := Quic.HeapFree.ARM64.reg
def copyPC (base : Address) := base - 54688
def actionPC (base : Address) := base - 53568
def randomPC (base : Address) := base - 53984

def words : List (BitVec 32) :=
  Registered.armSites.map fun i =>
    Registered.armImage[i + 3]!.toBitVec ++ Registered.armImage[i + 2]!.toBitVec ++
      Registered.armImage[i + 1]!.toBitVec ++ Registered.armImage[i]!.toBitVec

def wrapper (base : Address) : Program := Program.ofWords base words [] noSyscalls
def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := offset base (4*i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observe (base : Address) (k : Nat) (s : State) : Event :=
  ⟨offset base (4*k),4,match k with
    | 0 => [(.write, s.sp + (-144), 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 8 => [(.read, reg s 20 + 8, 8)]
    | 9 => [(.read, reg s 20 + 24, 8)]
    | 16 => [(.write, reg s 9, 16)]
    | 17 => [(.read, reg s 28 + 8, 8)]
    | 22 => [(.read, s.sp + 128, 8)]
    | 23 => [(.read, reg s 28 + 8, 8)]
    | 26 => [(.read, reg s 23 + 16, 8)]
    | 27 => [(.write, reg s 22 + 16, 8)]
    | 31 => [(.write, s.sp + 96, 8)]
    | 33 => [(.write, s.sp + 104, 8)]
    | 39 => [(.read, s.sp + 104, 8)]
    | 41 => [(.read, s.sp + 96, 8)]
    | 44 => [(.read, reg s 1, 8)]
    | 45 => [(.write, reg s 0, 8)]
    | 49 => [(.read, reg s 1, 1)]
    | 50 => [(.write, reg s 0, 1)]
    | 53 => [(.write, reg s 22 + 56, 8)]
    | 58 => [(.read, reg s 24, 1)]
    | 60 => [(.write, reg s 24, 1)]
    | 61 => [(.write, reg s 24 + 1, 4)]
    | 62 => [(.read, reg s 20 + 24, 8)]
    | 63 => [(.write, reg s 24 + 5, 1)]
    | 65 => [(.read, reg s 20 + 16, 8)]
    | 66 => [(.write, s.sp + 96, 8)]
    | 68 => [(.write, s.sp + 104, 8)]
    | 74 => [(.read, s.sp + 104, 8)]
    | 76 => [(.read, s.sp + 96, 8)]
    | 79 => [(.read, reg s 1, 8)]
    | 80 => [(.write, reg s 0, 8)]
    | 84 => [(.read, reg s 1, 1)]
    | 85 => [(.write, reg s 0, 1)]
    | 88 => [(.read, reg s 20 + 8, 8)]
    | 89 => [(.write, reg s 0, 1)]
    | 90 => [(.read, reg s 20, 8)]
    | 91 => [(.write, s.sp + 96, 8)]
    | 93 => [(.write, s.sp + 104, 8)]
    | 99 => [(.read, s.sp + 104, 8)]
    | 101 => [(.read, s.sp + 96, 8)]
    | 104 => [(.read, reg s 1, 8)]
    | 105 => [(.write, reg s 0, 8)]
    | 109 => [(.read, reg s 1, 1)]
    | 110 => [(.write, reg s 0, 1)]
    | 113 => [(.write, reg s 0, 1)]
    | 114 => [(.write, reg s 0 + 1, 1)]
    | 115 => [(.write, reg s 0 + 2, 1)]
    | 117 => [(.write, reg s 0 + 3, 1)]
    | 118 => [(.read, s.sp + 80, 16)]
    | 119 => [(.read, s.sp + 64, 16)]
    | 120 => [(.read, s.sp + 48, 16)]
    | 121 => [(.read, s.sp + 32, 16)]
    | 122 => [(.read, s.sp + 16, 16)]
    | 123 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 125) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((wrapper base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.SendVN.ARM64
