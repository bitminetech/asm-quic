import Expected.QuicUnprotectLinked
import Expected.QuicRandomARM64Entry

namespace Quic.Unprotect.ARM64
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
    | 0 => [(.write, s.sp - 112, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 21 => [(.write, s.sp + 96, 8)]
    | 23 => [(.write, s.sp + 104, 8)]
    | 29 => [(.read, s.sp + 104, 8)]
    | 31 => [(.read, s.sp + 96, 8)]
    | 34 => [(.read, reg s 1, 8)]
    | 35 => [(.write, reg s 0, 8)]
    | 39 => [(.read, reg s 1, 1)]
    | 40 => [(.write, reg s 0, 1)]
    | 48 => [(.read, reg s 20, 1)]
    | 49 => [(.read, reg s 24 + 3384, 1)]
    | 56 => [(.write, reg s 1, 8)]
    | 57 => [(.read, reg s 20, 1)]
    | 58 => [(.write, reg s 0, 8)]
    | 60 => [(.read, reg s 10, 1)]
    | 61 => [(.write, reg s 0 + 1, 1)]
    | 62 => [(.read, reg s 10 + 1, 1)]
    | 63 => [(.write, reg s 0 + 2, 1)]
    | 64 => [(.read, reg s 10 + 2, 1)]
    | 65 => [(.write, reg s 0 + 3, 1)]
    | 66 => [(.read, reg s 10 + 3, 1)]
    | 67 => [(.write, reg s 0 + 4, 1)]
    | 71 => [(.read, reg s 9 + 1, 1)]
    | 72 => [(.write, reg s 10, 1)]
    | 73 => [(.read, reg s 9 + 2, 1)]
    | 74 => [(.write, reg s 10 + 1, 1)]
    | 75 => [(.read, reg s 9 + 3, 1)]
    | 76 => [(.write, reg s 10 + 2, 1)]
    | 77 => [(.read, reg s 9 + 4, 1)]
    | 78 => [(.write, reg s 10 + 3, 1)]
    | 79 => [(.read, reg s 9, 1)]
    | 80 => [(.write, reg s 20, 1)]
    | 82 => [(.read, s.sp + 80, 16)]
    | 83 => [(.read, s.sp + 64, 16)]
    | 84 => [(.read, s.sp + 48, 16)]
    | 85 => [(.read, s.sp + 32, 16)]
    | 86 => [(.read, s.sp + 16, 16)]
    | 87 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Path (win : Bool) (base : Address) : State → List Event → State → Prop
  | done (s) : Path win base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 89) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper win base).fetchMem s.mem s.pc = some i)
      (rest : Path win base ((wrapper win base).evalInst i s) tail t) :
      Path win base s (observe base k s :: tail) t

end Quic.Unprotect.ARM64
