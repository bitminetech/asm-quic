import Proofs.QuicLayoutRVValidate

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

attribute [local irreducible] readWord byteAt word

def checksTrace (c : Context) := (validation (cfg c)).path.map (Action.event c)

private theorem sameConfig {c d : Context} (same : key c = key d)
    (out : resultSize ≤ (key c).outputExtent) (room : configPrefix ≤ (key c).configExtent) :
    cfg c = cfg d := by
  have words := congrArg Registered.Public.configWords same
  have out' := out
  have room' := room
  rw [same] at out' room'
  have fields (x : Context) (a : configPrefix ≤ (key x).configExtent)
      (b : resultSize ≤ (key x).outputExtent) :
      (key x).configWords = configOffsets.map (readWord (byteAt x x.configPtr)) := if_pos ⟨a,b⟩
  rw [fields _ room out, fields _ room' out'] at words
  simp only [configOffsets, List.map_cons, List.map_nil, List.cons.injEq, and_true] at words
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := words
  simp only [cfg, config, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]

theorem sameChecks {c d : Context} (same : key c = key d)
    (out : resultSize ≤ (key c).outputExtent) (room : configPrefix ≤ (key c).configExtent) :
    checksTrace c = checksTrace d ∧ cfg c = cfg d := by
  have h := sameConfig same out room
  refine ⟨?_, h⟩
  unfold checksTrace
  rw [h, show Action.event c = Action.event d from funext (Action.public_event same)]

theorem checksSafe {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    (checksTrace entry.context).length ≤ 58 ∧
      ∀ o ∈ checksTrace entry.context, SafeObservation load entry o := by
  have ok := (validation_block h room).1
  exact ⟨by rw [checksTrace, List.length_map]; exact ok.1, ok.safe h room⟩

end Quic.Layout.RISCV64
