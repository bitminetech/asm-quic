import Expected.QuicSetLossTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

inductive ScalarKind where
  | move
  | sum
  | literal
  | increment
  | pointer

structure ScalarSite where
  site : Nat
  kind : ScalarKind
  destination : BitVec 5
  left : BitVec 5
  right : BitVec 5
  immediate : BitVec 12

def scalarSite : Fin 33 → ScalarSite
  | 0 => ⟨20, .move, 11, 18, 0, 0⟩
  | 1 => ⟨34, .sum, 10, 10, 9, 0⟩
  | 2 => ⟨44, .move, 19, 5, 0, 0⟩
  | 3 => ⟨46, .increment, 18, 18, 0, 1⟩
  | 4 => ⟨48, .literal, 5, 0, 0, 3⟩
  | 5 => ⟨54, .literal, 5, 0, 0, -1⟩
  | 6 => ⟨64, .literal, 6, 0, 0, 3⟩
  | 7 => ⟨70, .literal, 18, 0, 0, 0⟩
  | 8 => ⟨72, .move, 11, 18, 0, 0⟩
  | 9 => ⟨86, .sum, 10, 10, 9, 0⟩
  | 10 => ⟨88, .move, 20, 10, 0, 0⟩
  | 11 => ⟨98, .literal, 6, 0, 0, 2⟩
  | 12 => ⟨116, .move, 10, 9, 0, 0⟩
  | 13 => ⟨118, .move, 11, 18, 0, 0⟩
  | 14 => ⟨122, .pointer, 11, 2, 0, 48⟩
  | 15 => ⟨124, .pointer, 12, 2, 0, 56⟩
  | 16 => ⟨136, .literal, 10, 0, 0, -1⟩
  | 17 => ⟨142, .sum, 5, 5, 10, 0⟩
  | 18 => ⟨148, .literal, 6, 0, 0, -1⟩
  | 19 => ⟨154, .literal, 5, 0, 0, -2⟩
  | 20 => ⟨160, .move, 19, 5, 0, 0⟩
  | 21 => ⟨162, .increment, 18, 18, 0, 1⟩
  | 22 => ⟨164, .literal, 5, 0, 0, 3⟩
  | 23 => ⟨170, .literal, 5, 0, 0, -1⟩
  | 24 => ⟨196, .move, 10, 9, 0, 0⟩
  | 25 => ⟨198, .literal, 11, 0, 0, 0⟩
  | 26 => ⟨202, .pointer, 11, 2, 0, 48⟩
  | 27 => ⟨204, .pointer, 12, 2, 0, 56⟩
  | 28 => ⟨216, .literal, 10, 0, 0, -1⟩
  | 29 => ⟨224, .sum, 5, 5, 10, 0⟩
  | 30 => ⟨230, .literal, 6, 0, 0, -1⟩
  | 31 => ⟨236, .literal, 5, 0, 0, -2⟩
  | _ => ⟨238, .move, 19, 5, 0, 0⟩

def assigned (spec : ScalarSite) (s : RAMMachine) (value : Word) : RAMMachine :=
  match spec.destination with
  | 5 => put s .x5 value
  | 6 => put s .x6 value
  | 10 => put s .x10 value
  | 11 => put s .x11 value
  | 12 => put s .x12 value
  | 18 => put s .x18 value
  | 19 => put s .x19 value
  | _ => put s .x20 value

def scalarValue (spec : ScalarSite) (lhs rhs : Word) : Word :=
  match spec.kind with
  | .move => lhs
  | .sum => lhs + rhs
  | .literal | .increment | .pointer => lhs + spec.immediate.signExtend 64

def ScalarExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base lhs rhs : Word) (s : RAMMachine) (i : Fin 33),
    let spec := scalarSite i
    let pc := base + BitVec.ofNat 64 spec.site
    let next := pc + 2
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    (rX_bits (.Regidx spec.left)).run stage = .ok lhs stage →
    (rX_bits (.Regidx spec.right)).run stage = .ok rhs stage →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword spec.site) (halfword (spec.site + 2)) →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
       t = put (assigned spec stage (scalarValue spec lhs rhs)) .PC next

end Quic.SetLossTimer.RISCV64
