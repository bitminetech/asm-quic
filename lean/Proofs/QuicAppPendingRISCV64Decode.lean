import Proofs.RISCV64LinuxRAM
import Models.QuicAppPendingLinked

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

def fetchImage : List (BitVec 8) := Linked.riscv64.map UInt8.toBitVec

def sites : List Nat :=
  [0, 2, 4, 6, 8, 12, 14, 18, 22, 26, 28, 32, 36, 38, 42, 46,
   50, 54, 56, 60, 64, 66, 70, 74, 78, 82, 86, 88, 92, 96, 100, 104,
   108, 112, 114, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164,
   168, 172, 176, 180, 184, 188, 192, 196, 198, 202, 206, 208, 210, 214, 218, 222,
   226, 230, 234, 238, 242, 246, 248, 252, 254, 258, 260, 262, 266, 268]

def half (off : Nat) : BitVec 16 := fetchImage[off + 1]! ++ fetchImage[off]!
def word (off : Nat) : BitVec 32 := half (off + 2) ++ half off

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

def instructionAt : Nat → instruction
  | 0 => .C_LD (0, cr 3, cr 3)
  | 2 => .C_ADD (r 11, r 10)
  | 4 => .C_LD (0, cr 4, cr 4)
  | 6 => .C_BEQZ (13, cr 4)
  | 8 => .LOAD (8, r 11, r 5, false, 8)
  | 12 => .C_LI (2, r 6)
  | 14 => .BTYPE (248, r 6, r 5, .BNE)
  | 18 => .LOAD (1336, r 11, r 5, false, 8)
  | 22 => .ITYPE (6, r 5, r 5, .ANDI)
  | 26 => .C_LI (2, r 6)
  | 28 => .BTYPE (234, r 6, r 5, .BNE)
  | 32 => .LOAD (72, r 11, r 5, false, 8)
  | 36 => .C_LUI (6, r 6)
  | 38 => .ITYPE (448, r 6, r 6, .ADDI)
  | 42 => .RTYPE (r 6, r 5, r 5, .AND)
  | 46 => .BTYPE (206, r 0, r 5, .BNE)
  | 50 => .LOAD (224, r 11, r 5, false, 8)
  | 54 => .C_LI ((-1), r 14)
  | 56 => .BTYPE (196, r 14, r 5, .BNE)
  | 60 => .LOAD (928, r 10, r 5, false, 8)
  | 64 => .C_ADD (r 10, r 5)
  | 66 => .ITYPE (2047, r 11, r 31, .ADDI)
  | 70 => .LOAD (137, r 31, r 5, false, 8)
  | 74 => .ITYPE (352, r 0, r 15, .ADDI)
  | 78 => .BTYPE (184, r 14, r 5, .BEQ)
  | 82 => .MUL (r 15, r 5, r 6, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })
  | 86 => .C_ADD (r 6, r 10)
  | 88 => .LOAD (24, r 6, r 5, false, 8)
  | 92 => .LOAD (32, r 6, r 7, false, 8)
  | 96 => .BTYPE ((-18), r 14, r 7, .BEQ)
  | 100 => .LOAD (48, r 6, r 7, false, 8)
  | 104 => .ITYPE (1536, r 7, r 16, .ANDI)
  | 108 => .BTYPE (144, r 0, r 16, .BNE)
  | 112 => .C_BEQZ (48, cr 4)
  | 114 => .C_LUI (1, r 16)
  | 116 => .RTYPE (r 16, r 7, r 16, .AND)
  | 120 => .BTYPE (12, r 0, r 16, .BEQ)
  | 124 => .ITYPE (256, r 7, r 16, .ANDI)
  | 128 => .BTYPE (124, r 0, r 16, .BEQ)
  | 132 => .SHIFTIOP (11, r 7, r 16, .SRLI)
  | 136 => .ITYPE (1, r 16, r 16, .ANDI)
  | 140 => .BTYPE ((-62), r 0, r 16, .BNE)
  | 144 => .LOAD (128, r 6, r 16, true, 1)
  | 148 => .BTYPE (104, r 0, r 16, .BNE)
  | 152 => .LOAD (104, r 6, r 16, false, 8)
  | 156 => .LOAD (96, r 6, r 17, false, 8)
  | 160 => .BTYPE (38, r 17, r 16, .BEQ)
  | 164 => .BTYPE ((-86), r 16, r 17, .BLTU)
  | 168 => .LOAD (120, r 6, r 17, false, 8)
  | 172 => .BTYPE ((-94), r 17, r 16, .BGEU)
  | 176 => .ITYPE (2047, r 11, r 31, .ADDI)
  | 180 => .LOAD (73, r 31, r 16, false, 8)
  | 184 => .ITYPE (2047, r 11, r 31, .ADDI)
  | 188 => .LOAD (65, r 31, r 17, false, 8)
  | 192 => .BTYPE (60, r 17, r 16, .BLTU)
  | 196 => .C_J (-59)
  | 198 => .ITYPE (128, r 7, r 16, .ANDI)
  | 202 => .BTYPE (50, r 0, r 16, .BNE)
  | 206 => .C_J 18
  | 208 => .C_LUI (1, r 16)
  | 210 => .ITYPE (128, r 16, r 16, .ADDI)
  | 214 => .RTYPE (r 16, r 7, r 16, .AND)
  | 218 => .BTYPE (34, r 0, r 16, .BNE)
  | 222 => .LOAD (128, r 6, r 16, true, 1)
  | 226 => .BTYPE (26, r 0, r 16, .BNE)
  | 230 => .LOAD (104, r 6, r 16, false, 8)
  | 234 => .LOAD (96, r 6, r 17, false, 8)
  | 238 => .BTYPE (14, r 17, r 16, .BLTU)
  | 242 => .ITYPE (48, r 7, r 7, .ANDI)
  | 246 => .C_LI (16, r 16)
  | 248 => .BTYPE ((-170), r 16, r 7, .BNE)
  | 252 => .C_LI (1, r 5)
  | 254 => .STORE (0, r 5, r 13, 8)
  | 258 => .C_LI (0, r 10)
  | 260 => .C_JR (r 1)
  | 262 => .STORE (0, r 0, r 13, 8)
  | 266 => .C_LI (0, r 10)
  | 268 => .C_JR (r 1)
  | _ => .ILLEGAL 0

private theorem decode_register (bits : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards bits).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb bits 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode_mul_op (s : RAMMachine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (word 82) 14 12)).run s =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } s := rfl

set_option maxHeartbeats 10000000 in
theorem decode_linked {zmmulEnabled : Bool} (s : RAMMachine) (off : Nat) (inImage : off ∈ sites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (multiply : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok zmmulEnabled s) :
    (if isRVC (half off) then encdec_compressed_backwards (half off)
      else encdec_backwards (word off)).run s = .ok (instructionAt off) s := by
  simp only [sites, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change EStateM.run (if isRVC _ then _ else _) s = _
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        multiply, zmmul, pause_enabled, decode_mul_op, ↓reduceIte, Bool.true_or]
    rfl

def address (base : Address) (off : Nat) : Address :=
  base + BitVec.ofNat 64 off

/-- The linked image uses only these compressed Sail expansions. -/
def expand (instr : instruction) : instruction :=
  let result := match instr with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_ADD (src, dst) => execute_C_ADD src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_BEQZ (off, src) => execute_C_BEQZ off src
    | .C_J off => execute_C_J off
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => instr

/-- The decoded integer constructors retire through their generated Sail
handlers. Unrelated constructors are outside the linked instruction image. -/
def executeSite (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, base, width) => execute_STORE imm src base width
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .UTYPE (imm, dst, .LUI) => execute_UTYPE imm dst .LUI
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (off, rhs, lhs, op) => execute_BTYPE off rhs lhs op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .JAL (off, dst) => execute_JAL off dst
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

/-- The grant is for the current guest mapping and machine state. Output stores
may change mutable physical RAM while subsequent fetches use the surviving
executable grants. -/
theorem retire_site {s after : RAMMachine} {mapping : LinuxMapping}
    {base next : Address} {off : Nat} {zmmulEnabled : Bool}
    (inImage : off ∈ sites) (atPC : s.regs.get? .PC = some (address base off))
    (aligned : Sail.BitVec.access (address base off) 0 = 0#1)
    (grant : FetchGranules mapping s (address base off) (half off) (half (off + 2)))
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (multiply : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok zmmulEnabled s)
    (effect : (executeSite (instructionAt off)).run
      (put s .nextPC (address base off + (if isRVC (half off) then 2 else 4))) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put after .PC next) := by
  have fetched := fetch_from_mapping (address base off) (half off) (half (off + 2))
    atPC aligned compressed grant
  have decoded := decode_linked s off inImage compressed landing multiply zmmul
  cases width : isRVC (half off)
  · simp only [width, Bool.false_eq_true, if_false] at fetched decoded effect
    exact retire_base executeSite (word off) (instructionAt off) (address base off) next
      atPC fetched decoded effect atNext
  · simp only [width, if_true] at fetched decoded effect
    exact retire_compressed executeSite (half off) (instructionAt off) (address base off) next
      atPC fetched decoded effect atNext

end Quic.AppPending.RISCV64
