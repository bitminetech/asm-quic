import Expected.QuicExpandLabelLinked
import Expected.QuicRandomARM64Entry

namespace Quic.ExpandLabel.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

abbrev reg := Quic.HeapFree.ARM64.reg
def copyPC (base : Address) := base - 2528
def hmacPC (win : Bool) (base : Address) := if win then base - 34048 else base + 74304

def words (win : Bool) : List (BitVec 32) :=
  Registered.armSites.map fun i =>
    (Registered.armImage win)[i + 3]!.toBitVec ++ (Registered.armImage win)[i + 2]!.toBitVec ++
      (Registered.armImage win)[i + 1]!.toBitVec ++ (Registered.armImage win)[i]!.toBitVec

def wrapper (win : Bool) (base : Address) : Program := Program.ofWords base (words win) [] noSyscalls
def HasImage (win : Bool) (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin (words win).length,
    let pc := offset base (4*i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words win)[i.val]

def observe (base : Address) (k : Nat) (s : State) : Event :=
  ⟨offset base (4*k),4,match k with
    | 0 => [(.write, s.sp + (-112), 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 16 => [(.write, s.sp + 16, 8)]
    | 21 => [(.write, s.sp + 0, 8)]
    | 23 => [(.write, s.sp + 8, 8)]
    | 24 => [(.read, reg s 19, 16)]
    | 25 => [(.write, s.sp + 24, 16)]
    | 26 => [(.read, reg s 19 + 16, 16)]
    | 27 => [(.write, s.sp + 40, 16)]
    | 30 => [(.write, reg s 26, 1)]
    | 31 => [(.write, reg s 26 + 1, 1)]
    | 33 => [(.write, reg s 26 + 2, 1)]
    | 38 => [(.write, reg s 26 + 3, 8)]
    | 42 => [(.write, s.sp + 560, 8)]
    | 44 => [(.write, s.sp + 568, 8)]
    | 50 => [(.read, s.sp + 568, 8)]
    | 52 => [(.read, s.sp + 560, 8)]
    | 55 => [(.read, reg s 1, 8)]
    | 56 => [(.write, reg s 0, 8)]
    | 60 => [(.read, reg s 1, 1)]
    | 61 => [(.write, reg s 0, 1)]
    | 64 => [(.write, reg s 0, 1)]
    | 67 => [(.write, s.sp + 560, 8)]
    | 69 => [(.write, s.sp + 568, 8)]
    | 75 => [(.read, s.sp + 568, 8)]
    | 77 => [(.read, s.sp + 560, 8)]
    | 80 => [(.read, reg s 1, 8)]
    | 81 => [(.write, reg s 0, 8)]
    | 85 => [(.read, reg s 1, 1)]
    | 86 => [(.write, reg s 0, 1)]
    | 90 => [(.write, s.sp + 72, 8)]
    | 95 => [(.write, s.sp + 56, 8)]
    | 97 => [(.write, s.sp + 64, 8)]
    | 98 => [(.write, s.sp + 160, 8)]
    | 100 => [(.write, s.sp + 168, 8)]
    | 102 => [(.write, s.sp + 376, 8)]
    | 112 => [(.write, s.sp + 560, 8)]
    | 114 => [(.write, s.sp + 568, 8)]
    | 120 => [(.read, s.sp + 568, 8)]
    | 122 => [(.read, s.sp + 560, 8)]
    | 125 => [(.read, reg s 1, 8)]
    | 126 => [(.write, reg s 0, 8)]
    | 130 => [(.read, reg s 1, 1)]
    | 131 => [(.write, reg s 0, 1)]
    | 135 => [(.read, s.sp + 80, 16)]
    | 136 => [(.read, s.sp + 64, 16)]
    | 137 => [(.read, s.sp + 48, 16)]
    | 138 => [(.read, s.sp + 32, 16)]
    | 139 => [(.read, s.sp + 16, 16)]
    | 140 => [(.read, s.sp + 0, 16)]
    | _ => []⟩

inductive Path (win : Bool) (base : Address) : State → List Event → State → Prop
  | done (s) : Path win base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 142) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper win base).fetchMem s.mem s.pc = some i)
      (rest : Path win base ((wrapper win base).evalInst i s) tail t) :
      Path win base s (observe base k s :: tail) t

end Quic.ExpandLabel.ARM64
