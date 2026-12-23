import Expected.QuicHpCoreLinked
import Expected.QuicRandomARM64Entry

namespace Quic.HpCore.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

abbrev reg := Quic.HeapFree.ARM64.reg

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
    | 0 => [(.write, s.sp - 96, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 9 => [(.read, reg s 1, 8)]
    | 10 => [(.read, reg s 1 + 8, 8)]
    | 11 => [(.write, s.sp + 80, 16)]
    | 13 => [(.write, s.sp + 16, 8)]
    | 18 => [(.write, s.sp, 8)]
    | 20 => [(.write, s.sp + 8, 8)]
    | 21 => [(.write, s.sp + 24, 16)]
    | 23 => [(.write, s.sp + 40, 8)]
    | 29 => [(.read, s.sp + 64, 16)]
    | 30 => [(.write, reg s 20, 16)]
    | 32 => [(.read, s.sp + 80, 16)]
    | 33 => [(.read, s.sp + 64, 16)]
    | 34 => [(.read, s.sp + 48, 16)]
    | 35 => [(.read, s.sp + 32, 16)]
    | 36 => [(.read, s.sp + 16, 16)]
    | 37 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Path (win : Bool) (base : Address) : State → List Event → State → Prop
  | done (s) : Path win base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 39) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper win base).fetchMem s.mem s.pc = some i)
      (rest : Path win base ((wrapper win base).evalInst i s) tail t) :
      Path win base s (observe base k s :: tail) t

end Quic.HpCore.ARM64
