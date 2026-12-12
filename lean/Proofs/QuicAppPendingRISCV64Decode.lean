import Proofs.RISCV64LinuxRAM
import Models.QuicAppPendingRISCV64Decode

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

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
