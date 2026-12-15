import Expected.QuicV2RISCV64World

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false


def executeBody (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_MV (a,b) => execute_C_MV a b
    | .C_ADD (a,b) => execute_C_ADD a b
    | .C_ADDI4SPN (a,b) => execute_C_ADDI4SPN a b
    | .C_ADDI (a,b) => execute_C_ADDI a b
    | .C_LI (a,b) => execute_C_LI a b
    | .C_BNEZ (a,b) => execute_C_BNEZ a b
    | .C_BEQZ (a,b) => execute_C_BEQZ a b
    | .C_SDSP (a,b) => execute_C_SDSP a b
    | .C_LDSP (a,b) => execute_C_LDSP a b
    | .C_J off => execute_C_J off
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.LOAD (off,src,dst,z,w)) => execute_LOAD off src dst z w
  | .ExecuteAs (.STORE (off,src,dst,w)) => execute_STORE off src dst w
  | .ExecuteAs (.ITYPE (off,src,dst,.ADDI)) => execute_ITYPE off src dst .ADDI
  | .ExecuteAs (.RTYPE (a,b,d,op)) => execute_RTYPE a b d op
  | .ExecuteAs (.BTYPE (off,a,b,op)) => execute_BTYPE off a b op
  | .ExecuteAs (.JAL (off,dst)) => execute_JAL off dst
  | _ => pure (.Illegal_Instruction ())

def spot (g : Guest) (i : Nat) := relativeAddress g.base i
def At (g : Guest) (m : RAMMachine) (i : Nat) := m.regs.get? .PC = some (spot g i)

def accessAt (s : RAMMachine) (off : Nat) : Option (Option (Address × Nat) × Option (Address × Nat)) := do
  match off with
  | 30 => pure (some (← s.regs.get? .x11,8),none)
  | 46 | 118 => pure (some (relativeAddress (← s.regs.get? .x2) 128,8),none)
  | 48 | 120 => pure (some (relativeAddress (← s.regs.get? .x2) 136,8),none)
  | 122 => pure (some (relativeAddress (← s.regs.get? .x2) 144,8),none)
  | 60 => pure (none,some (relativeAddress (← s.regs.get? .x2) 144,8))
  | 74 => pure (none,some (relativeAddress (← s.regs.get? .x2) 120,8))
  | 84 => pure (some (← s.regs.get? .x16,1),none)
  | 92 => pure (none,some (← s.regs.get? .x17,1))
  | 138 => pure (none,some (← s.regs.get? .x19,8))
  | 142 => pure (none,some (relativeAddress (← s.regs.get? .x19) 8,8))
  | 146 => pure (none,some (relativeAddress (← s.regs.get? .x19) 16,8))
  | _ => pure (none,none)

inductive Chain (g : Guest) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (m) : Chain g m [] m
  | next {s t u off events rw}
      (pc : At g s off) (lo : 28 ≤ off) (hi : off < 156)
      (access : accessAt s off = some rw)
      (step : (retireFetched executeBody).run s = .ok true t)
      (tail : Chain g t events u) : Chain g s ((spot g off,rw)::events) u
  | invoke {c : Quic.Vget.RISCV64.Context} {t u events}
      (entry : Quic.Vget.RISCV64.Entry c) (base : c.base = g.leaf)
      (resume : c.target = spot g 44 ∨ c.target = spot g 116)
      (path : Quic.Vget.RISCV64.Fetched c.base c.initial (Quic.Vget.RISCV64.expectedTrace c) t)
      (result : t.mem = Quic.Vget.RISCV64.referenceMemory c)
      (ret : Quic.Vget.RISCV64.NormalReturn c t)
      (tail : Chain g t events u) :
      Chain g c.initial (Quic.Vget.RISCV64.expectedTrace c ++ events) u

end Quic.V2.RISCV64
