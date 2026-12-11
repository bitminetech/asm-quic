import Expected.QuicOnAckRVEntry

noncomputable section
namespace Quic.OnAck.RISCV64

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

theorem entry_decode : EntryDecodeExpected := by
  intro s compressed landing
  have h₀ : half 0x1c = 0x8caa := by decide +kernel
  have h₁ : half 0x1e = 0x6184 := by decide +kernel
  have h₂ : half 0x20 = 0x94e6 := by decide +kernel
  have h₃ : half 0x26 = 0x89b2 := by decide +kernel
  have w₀ : word 0x22 = 0x0085b903 := by decide +kernel
  have w₁ : word 0x28 = 0x0105ba03 := by decide +kernel
  have w₂ : word 0x2c = 0x0185ba83 := by decide +kernel
  constructor
  · simp only [compressedSites, List.map_cons, List.map_nil, h₀, h₁, h₂, h₃]
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeReg,
      compressed, ↓reduceIte]
    rfl
  · simp only [baseSites, List.map_cons, List.map_nil, w₀, w₁, w₂]
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeReg,
      pauseEnabled, landing, ↓reduceIte]
    rfl

theorem entry_expansion : EntryExpansionExpected := by rfl

end Quic.OnAck.RISCV64
