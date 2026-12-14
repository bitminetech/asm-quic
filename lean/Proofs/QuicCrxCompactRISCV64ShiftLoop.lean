import Proofs.QuicCrxCompactRISCV64ShiftNext
import Proofs.QuicCrxCompactRISCV64ShiftCounter

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def shiftTrace (b space : Word) (i : Nat) : Nat → List Observation
  | 0 => [plain b 200,plain b 204]
  | n+1 => [plain b 200,plain b 204] ++
    (shiftNextTrace b (slotAt space (i+1)) ++ shiftTrace b space (i+1) n)

theorem shiftLoop (entry : Entered machine l s) (i n : Nat) (bound : i+n < 4)
    (c : Cursor l s 200) (h : Shifting c i (n+1)) :
    ∃ t : Cursor l s 240, Executes l s (shiftTrace l.actualEntry (key l s).space i n) c.cpu t.cpu ∧
      Stable t ∧ liveByte s t.cpu = shiftRest (key l s).space (takenWord l s) n i (liveByte s c.cpu) := by
  induction n generalizing i c with
  | zero =>
    obtain ⟨d,run,hd,same⟩ := shiftCounter entry c h (by decide)
    exact ⟨d,run,hd.toStable,same⟩
  | succ n ih =>
    have step := shiftCounter entry c h (by omega)
    rw [if_neg (Nat.succ_ne_zero n)] at step
    obtain ⟨d,first,hd,still⟩ := step
    obtain ⟨e,body,he,changed⟩ := shiftNext entry d hd (by omega)
    obtain ⟨t,rest,stable,final⟩ := ih (i+1) (by omega) e he
    rw [changed,still] at final
    exact ⟨t,chainAppend first (chainAppend body rest),stable,final⟩

theorem shiftTraceLen (b space : Word) (i n : Nat) : (shiftTrace b space i n).length = 2+10*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [shiftTrace,List.length_append,List.length_append,ih]
    change 2 + (8 + (2 + 10*n)) = _
    omega

theorem shiftSafe (entry : Entered machine l s) (ctx : Changes l s last)
    (i n : Nat) (limit : i+n < (countWord l s).toNat) :
    ∀ o ∈ shiftTrace l.actualEntry (key l s).space i n,
      Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  induction n generalizing i with
  | zero =>
    intro o mem
    simp [shiftTrace] at mem
    rcases mem with rfl | rfl
    · exact idleSafe entry 200 (by decide +kernel)
    · exact idleSafe entry 204 (by decide +kernel)
  | succ n ih =>
    intro o mem
    rw [shiftTrace] at mem
    have inside : i+1 < (countWord l s).toNat := by omega
    rcases List.mem_append.mp mem with front | tail
    · simp at front
      rcases front with rfl | rfl
      · exact idleSafe entry 200 (by decide +kernel)
      · exact idleSafe entry 204 (by decide +kernel)
    rcases List.mem_append.mp tail with one | rest
    · simp only [shiftNextTrace,List.mem_cons,List.not_mem_nil,or_false] at one
      rcases one with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact idleSafe entry 208 (by decide +kernel)
      · simpa only [slot,offsetZero] using
          slotReadSafe entry ctx.small _ inside 0 (by decide) 212 (by decide +kernel)
      · exact slotReadSafe entry ctx.small _ inside 8 (by decide) 216 (by decide +kernel)
      · exact idleSafe entry 220 (by decide +kernel)
      · exact idleSafe entry 224 (by decide +kernel)
      · simpa only [slot,offsetZero] using
          slotWriteSafe entry ctx _ inside 0 (by decide) 228 (by decide +kernel)
      · exact slotWriteSafe entry ctx _ inside 8 (by decide) 232 (by decide +kernel)
      · exact idleSafe entry 236 (by decide +kernel)
    · exact ih (i+1) (by omega) _ rest

end Quic.CrxCompact.RISCV64
