import Models.QuicAlpnLibp2pRISCV64
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r (x : BitVec 5) : regidx := .Regidx x

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 11, r 13, false, 8))
  | 2 => some (2, .ITYPE (0, r 0, r 17, .ADDI))
  | 4 => some (2, .ITYPE (4, r 0, r 14, .ADDI))
  | 6 => some (4, .BTYPE (134, r 14, r 13, .BLTU))
  | 10 => some (2, .UTYPE (16, r 14, .LUI))
  | 12 => some (2, .ITYPE (-1, r 14, r 14, .ADDI))
  | 14 => some (4, .BTYPE (126, r 13, r 14, .BLTU))
  | 18 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 22 => some (4, .LOAD (1, r 10, r 15, true, 1))
  | 26 => some (2, .SHIFTIOP (8, r 14, r 14, .SLLI))
  | 28 => some (2, .RTYPE (r 15, r 14, r 14, .OR))
  | 30 => some (2, .ITYPE (-2, r 13, r 13, .ADDI))
  | 32 => some (4, .BTYPE (108, r 14, r 13, .BNE))
  | 36 => some (2, .ITYPE (2, r 10, r 10, .ADDI))
  | 38 => some (4, .LOAD (0, r 10, r 14, true, 1))
  | 42 => some (2, .BTYPE (98, r 0, r 14, .BEQ))
  | 44 => some (2, .ITYPE (1, r 10, r 10, .ADDI))
  | 46 => some (2, .ITYPE (-1, r 13, r 13, .ADDI))
  | 48 => some (4, .BTYPE (92, r 14, r 13, .BLTU))
  | 52 => some (2, .ITYPE (6, r 0, r 15, .ADDI))
  | 54 => some (4, .BTYPE (78, r 15, r 14, .BNE))
  | 58 => some (4, .LOAD (0, r 10, r 15, true, 1))
  | 62 => some (4, .ITYPE (108, r 0, r 16, .ADDI))
  | 66 => some (4, .BTYPE (66, r 16, r 15, .BNE))
  | 70 => some (4, .LOAD (1, r 10, r 15, true, 1))
  | 74 => some (4, .ITYPE (105, r 0, r 16, .ADDI))
  | 78 => some (4, .BTYPE (54, r 16, r 15, .BNE))
  | 82 => some (4, .LOAD (2, r 10, r 15, true, 1))
  | 86 => some (4, .ITYPE (98, r 0, r 16, .ADDI))
  | 90 => some (4, .BTYPE (42, r 16, r 15, .BNE))
  | 94 => some (4, .LOAD (3, r 10, r 15, true, 1))
  | 98 => some (4, .ITYPE (112, r 0, r 16, .ADDI))
  | 102 => some (4, .BTYPE (30, r 16, r 15, .BNE))
  | 106 => some (4, .LOAD (4, r 10, r 15, true, 1))
  | 110 => some (4, .ITYPE (50, r 0, r 16, .ADDI))
  | 114 => some (4, .BTYPE (18, r 16, r 15, .BNE))
  | 118 => some (4, .LOAD (5, r 10, r 15, true, 1))
  | 122 => some (4, .ITYPE (112, r 0, r 16, .ADDI))
  | 126 => some (4, .BTYPE (6, r 16, r 15, .BNE))
  | 130 => some (2, .ITYPE (1, r 0, r 17, .ADDI))
  | 132 => some (2, .RTYPE (r 14, r 10, r 10, .ADD))
  | 134 => some (2, .RTYPE (r 14, r 13, r 13, .SUB))
  | 136 => some (2, .BTYPE (-98, r 0, r 13, .BNE))
  | 138 => some (2, .JAL (4, r 0))
  | 140 => some (2, .ITYPE (0, r 0, r 17, .ADDI))
  | 142 => some (4, .STORE (0, r 17, r 12, 8))
  | 146 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 148 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (i : Nat) : SailM instruction :=
  if isRVC (halfword i) then
    expand <$> encdec_compressed_backwards (halfword i)
  else
    expand <$> encdec_backwards (halfword (i+2) ++ halfword i)

private theorem run_decode_register (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

theorem partition :
    ((offsets.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = offsets ++ [150] := by
  decide +kernel

theorem decode_image (m : RAMMachine) (offset : Nat) (inImage : offset ∈ offsets)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt offset).run m = .ok (expandedAt offset).get!.2 m := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)] |
       rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     rfl)

theorem retire_of_fetchDecode (m after : RAMMachine) (pc next : Address) (width : Nat)
    (instr : instruction) (atPC : m.regs.get? .PC = some pc)
    (decoded : fetchDecode.run m = .ok (some (width, instr)) m)
    (effect : (execute instr).run (put m .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched execute).run m = .ok true (put after .PC next) := by
  unfold fetchDecode at decoded
  unfold retireFetched
  rw [run_bind] at decoded ⊢
  cases hfetch : (fetch ()).run m with
  | error => simp [hfetch] at decoded
  | ok result mid =>
    cases result <;> simp only [hfetch, run_bind, run_pure] at decoded ⊢
    case F_Base word =>
      cases h : (encdec_backwards word).run mid <;> simp only [h] at decoded ⊢
      case error => contradiction
      case ok =>
        simp only [EStateM.Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at decoded
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := decoded
        exact retire_decoded execute _ _ _ _ atPC effect atNext
    case F_RVC word =>
      cases h : (encdec_compressed_backwards word).run mid <;> simp only [h] at decoded ⊢
      case error => contradiction
      case ok =>
        simp only [EStateM.Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at decoded
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := decoded
        exact retire_decoded execute _ _ _ _ atPC effect atNext
    all_goals
      have h := congrArg (fun x => match x with | .ok v _ => v.isSome | .error _ _ => false) decoded
      cases h

theorem fetchedExpanded {l : Quic.Put24.Contract.Load .linuxRV} {s : State}
    (entry : Loaded l s) (framed : ProtectedFrame s.footprint s.cpu live)
    (i : Nat) (hi : i ∈ offsets) (atPC : live.regs.get? .PC = some (address l.actualEntry i))
    (aligned : Sail.BitVec.access (address l.actualEntry i) 0 = 0#1) :
    ∃ raw, fetchDecode.run live = .ok (some ((expandedAt i).get!.1, raw)) live ∧
      expand raw = (expandedAt i).get!.2 := by
  have compressed := zca_of_frame framed entry.misa
  have landing := landing_disabled_of_frame framed entry.misa entry.senvcfg entry.menvcfg entry.user
  have grant := entry.fetch live framed i hi
  have fetched := fetch_from_mapping (address l.actualEntry i) (halfword i) (halfword (i+2))
    atPC aligned compressed (initialFetchGranules_to_fetchGranules grant)
  have dec := decode_image live i hi compressed landing
  have width : (expandedAt i).get!.1 = if isRVC (halfword i) then 2 else 4 := by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold fetchDecode
  rw [run_bind, fetched, width]
  by_cases hc : isRVC (halfword i) = true
  · simp only [decodeAt, hc, if_true, run_map] at dec
    simp only [hc, if_true, run_bind, run_pure]
    cases h : (encdec_compressed_backwards (halfword i)).run live with
    | error => simp [h] at dec
    | ok raw mid =>
      simp only [h, EStateM.Result.ok.injEq] at dec
      exact ⟨raw, by rw [dec.2], dec.1⟩
  · rw [decodeAt, if_neg hc, run_map] at dec
    rw [if_neg hc, if_neg hc]
    simp only [run_bind, run_pure]
    cases h : (encdec_backwards (halfword (i+2) ++ halfword i)).run live with
    | error => simp [h] at dec
    | ok raw mid =>
      simp only [h, EStateM.Result.ok.injEq] at dec
      exact ⟨raw, by rw [dec.2], dec.1⟩

end Quic.AlpnLibp2p.RISCV64
