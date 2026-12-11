import Expected.QuicOnAckRVCaller

noncomputable section
namespace Quic.OnAck.RISCV64.Caller

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem caller_decode : DecodeExpected := by
  intro link s enabled landing
  constructor
  · simp only [compressed, List.map_cons, List.map_nil]
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeReg, enabled, ↓reduceIte]
    rfl
  · cases link <;>
      simp only [base, Link.callWord, Link.displacement, List.map_cons, List.map_nil] <;>
      unfold encdec_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeReg, pauseEnabled, landing, ↓reduceIte] <;>
      rfl

theorem caller_expansion : CompressionExpected := ⟨rfl, rfl, rfl⟩

end Quic.OnAck.RISCV64.Caller
