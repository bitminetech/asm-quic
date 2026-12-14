import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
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
  | 7 => ⟨136, .literal, 18, 0, 0, 0⟩
  | 8 => ⟨138, .move, 11, 18, 0, 0⟩
  | 9 => ⟨152, .sum, 10, 10, 9, 0⟩
  | 10 => ⟨154, .move, 20, 10, 0, 0⟩
  | 11 => ⟨164, .literal, 6, 0, 0, 2⟩
  | 12 => ⟨182, .move, 10, 9, 0, 0⟩
  | 13 => ⟨184, .move, 11, 18, 0, 0⟩
  | 14 => ⟨188, .pointer, 11, 2, 0, 48⟩
  | 15 => ⟨190, .pointer, 12, 2, 0, 56⟩
  | 16 => ⟨202, .literal, 10, 0, 0, -1⟩
  | 17 => ⟨208, .sum, 5, 5, 10, 0⟩
  | 18 => ⟨214, .literal, 6, 0, 0, -1⟩
  | 19 => ⟨220, .literal, 5, 0, 0, -2⟩
  | 20 => ⟨226, .move, 19, 5, 0, 0⟩
  | 21 => ⟨228, .increment, 18, 18, 0, 1⟩
  | 22 => ⟨230, .literal, 5, 0, 0, 3⟩
  | 23 => ⟨236, .literal, 5, 0, 0, -1⟩
  | 24 => ⟨280, .move, 10, 9, 0, 0⟩
  | 25 => ⟨282, .literal, 11, 0, 0, 0⟩
  | 26 => ⟨286, .pointer, 11, 2, 0, 48⟩
  | 27 => ⟨288, .pointer, 12, 2, 0, 56⟩
  | 28 => ⟨300, .literal, 10, 0, 0, -1⟩
  | 29 => ⟨308, .sum, 5, 5, 10, 0⟩
  | 30 => ⟨314, .literal, 6, 0, 0, -1⟩
  | 31 => ⟨320, .literal, 5, 0, 0, -2⟩
  | _ => ⟨322, .move, 19, 5, 0, 0⟩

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

end Quic.SetLossTimer.RFC9002.RISCV64
