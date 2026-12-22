import Expected.QuicInitialDeriveLinked
import Expected.QuicRandomARM64Entry

namespace Quic.InitialDerive.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

abbrev reg := Quic.HeapFree.ARM64.reg
def copyPC (base : Address) := base - 3376
def hmacPC (win : Bool) (base : Address) := if win then base - 34896 else base + 73456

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
    | 0 => [(.write, s.sp - 112, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 10 => [(.read, reg s 19, 8)]
    | 12 => [(.write, s.sp + 16, 8)]
    | 17 => [(.write, s.sp, 8)]
    | 19 => [(.write, s.sp + 8, 8)]
    | 23 => [(.write, s.sp + 384, 8)]
    | 25 => [(.write, s.sp + 392, 8)]
    | 31 => [(.read, s.sp + 392, 8)]
    | 33 => [(.read, s.sp + 384, 8)]
    | 36 => [(.read, reg s 1, 8)]
    | 37 => [(.write, reg s 0, 8)]
    | 41 => [(.read, reg s 1, 1)]
    | 42 => [(.write, reg s 0, 1)]
    | 45 => [(.write, s.sp + 64, 8)]
    | 50 => [(.write, s.sp + 48, 8)]
    | 52 => [(.write, s.sp + 56, 8)]
    | 56 => [(.write, s.sp + 384, 8)]
    | 58 => [(.write, s.sp + 392, 8)]
    | 64 => [(.read, s.sp + 392, 8)]
    | 66 => [(.read, s.sp + 384, 8)]
    | 69 => [(.read, reg s 1, 8)]
    | 70 => [(.write, reg s 0, 8)]
    | 74 => [(.read, reg s 1, 1)]
    | 75 => [(.write, reg s 0, 1)]
    | 79 => [(.write, s.sp + 160, 8)]
    | 108 => [(.read, s.sp + 80, 16)]
    | 109 => [(.read, s.sp + 64, 16)]
    | 110 => [(.read, s.sp + 48, 16)]
    | 111 => [(.read, s.sp + 32, 16)]
    | 112 => [(.read, s.sp + 16, 16)]
    | 113 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Path (win : Bool) (base : Address) : State → List Event → State → Prop
  | done (s) : Path win base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 115) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper win base).fetchMem s.mem s.pc = some i)
      (rest : Path win base ((wrapper win base).evalInst i s) tail t) :
      Path win base s (observe base k s :: tail) t

end Quic.InitialDerive.ARM64
