import LeanRV64D.InstsEnd
import LeanRV64D.Fetch

noncomputable section
namespace Quic.Put24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource
private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl
private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl
private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_shift16 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01065293).run m = .ok (.SHIFTIOP (16, r 12, r 5, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_shift8 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00865293).run m = .ok (.SHIFTIOP (8, r 12, r 5, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store0 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00558023).run m = .ok (.STORE (0, r 5, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store1 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x005580a3).run m = .ok (.STORE (1, r 5, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store2 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00c58123).run m = .ok (.STORE (2, r 12, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_load (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6110).run m = .ok (.C_LD (0, c 2, c 4)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_zero (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4501).run m = .ok (.C_LI (0, r 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_return (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (r 1)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

end Quic.Put24.RISCV64
