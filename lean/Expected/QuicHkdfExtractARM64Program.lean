import Expected.QuicHkdfExtractLinked
import Expected.QuicRandomARM64Entry

namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

abbrev reg := Quic.HeapFree.ARM64.reg
def copyPC (base : Address) := base - 19744
def zeroPC (base : Address) := base - 19680
def hmacPC (win : Bool) (base : Address) := if win then base - 51264 else base + 57088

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
    | 12 => [(.write, s.sp + 16, 8)]
    | 17 => [(.write, s.sp + 0, 8)]
    | 19 => [(.write, s.sp + 8, 8)]
    | 20 => [(.write, s.sp + 72, 8)]
    | 25 => [(.write, s.sp + 56, 8)]
    | 27 => [(.write, s.sp + 64, 8)]
    | 30 => [(.write, s.sp + 368, 8)]
    | 35 => [(.write, s.sp + 368, 8)]
    | 42 => [(.write, s.sp + 368, 8)]
    | 44 => [(.write, s.sp + 376, 8)]
    | 50 => [(.read, s.sp + 376, 8)]
    | 52 => [(.read, s.sp + 368, 8)]
    | 55 => [(.read, reg s 1, 8)]
    | 56 => [(.write, reg s 0, 8)]
    | 60 => [(.read, reg s 1, 1)]
    | 61 => [(.write, reg s 0, 1)]
    | 68 => [(.write, s.sp + 368, 8)]
    | 70 => [(.write, s.sp + 376, 8)]
    | 76 => [(.read, s.sp + 376, 8)]
    | 78 => [(.read, s.sp + 368, 8)]
    | 81 => [(.read, reg s 1, 8)]
    | 82 => [(.write, reg s 0, 8)]
    | 86 => [(.read, reg s 1, 1)]
    | 87 => [(.write, reg s 0, 1)]
    | 91 => [(.write, s.sp + 112, 8)]
    | 98 => [(.read, s.sp + 80, 16)]
    | 99 => [(.read, s.sp + 64, 16)]
    | 100 => [(.read, s.sp + 48, 16)]
    | 101 => [(.read, s.sp + 32, 16)]
    | 102 => [(.read, s.sp + 16, 16)]
    | 103 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Path (win : Bool) (base : Address) : State → List Event → State → Prop
  | done (s) : Path win base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 105) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper win base).fetchMem s.mem s.pc = some i)
      (rest : Path win base ((wrapper win base).evalInst i s) tail t) :
      Path win base s (observe base k s :: tail) t

end Quic.HkdfExtract.ARM64
