import Expected.QuicIdleResetArithmetic
import Expected.QuicIdleResetLinked
import Expected.QuicPTOPeriodUncappedARM64Equal

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def words : List (BitVec 32) :=
  (List.range ((Linked.byteImage .linuxArm).length / 4)).map fun n =>
    let a := Linked.byteImage .linuxArm
    a[4*n+3]!.toBitVec ++ a[4*n+2]!.toBitVec ++ a[4*n+1]!.toBitVec ++ a[4*n]!.toBitVec

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := addr base i
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = words[i.val]

abbrev Event := Word × List (Word × Nat) × List (Word × Nat)

def observe (s : State) (i : Instr) : Event :=
  let (pc, r, w) := Quic.PTOPeriodUncapped.ARM64.observe s i
  let readAddress := fun (r : Reg) (off : Word) => s.readReg64 r + off
  match i with
  | .stp .W64 _ _ (.PreIndex r off) => (pc, [], [(readAddress r off, 16)])
  | .stp .W64 _ _ (.Offset r off) => (pc, [], [(readAddress r off, 16)])
  | .ldp .W64 _ _ _ (.PostIndex r _) => (pc, [(readAddress r 0, 16)], [])
  | .ldr _ .X64 _ _ (.Offset r off) => (pc, [(readAddress r off, 8)], [])
  | .str .X64 _ (.Offset r off) => (pc, [], [(readAddress r off, 8)])
  | _ => (pc, r.toList, w.toList)

def frame (s : State) : State :=
  {Quic.PTOPeriodUncapped.ARM64.ambient s with sp := 0, status := .Running}

inductive Fetched (p : Program) : State → List Event → State → Prop where
  | done (s : State) : Fetched p s [] s
  | next {s t : State} {i : Instr} {trace : List Event}
      (running : s.status = .Running)
      (fetch : p.fetchMem s.mem s.pc = some i)
      (preserved : frame (p.evalInst i s) = frame s)
      (remaining : Fetched p (p.evalInst i s) trace t) :
      Fetched p s (observe s i :: trace) t

def plain (base : Word) (i : Nat) : Event := (addr base i, [], [])

def convertOffsets (hi : Prop) [Decidable hi] : List Nat :=
  [6,7,8,9,10,11] ++ if hi then [15] else [12,13,14]

def chooseOffsets (localDisabled : Prop) [Decidable localDisabled] : List Nat :=
  16 :: (if localDisabled then [] else [17,18,19,20])

def SelectExpected : Prop :=
  ∀ base (s : State), s.pc = addr base 6 → s.status = .Running → HasImage base s.mem →
    ∃ t, Fetched (program base) s
        ((convertOffsets (maxMilliseconds < (ptr s 10).toNat) ++
          chooseOffsets (ptr s 9 = 0)).map (plain base)) t ∧
      t.pc = addr base 21 ∧ t.status = .Running ∧
      ptr t 10 = idleWait (ptr s 9) (ptr s 10) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ i, i ≠ 10 → i ≠ 11 → ptr t i = ptr s i

end Quic.IdleReset.ARM64
