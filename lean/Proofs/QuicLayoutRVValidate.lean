import Proofs.QuicLayoutRVCapacity

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

attribute [local irreducible] readWord byteAt word

def validation (x : Config) : Check :=
  (checkSize x).seq (
    (checkVersion x).seq (
    (checkKey x).seq (
    (checkConnPositive x).seq (
    (checkConnBound x).seq (
    (checkStreamsPositive x).seq (
    (checkStreamsBound x).seq (
    (checkHeapMinimum x).seq (
    (checkHeapMaximum x).seq (
    (checkPower x).seq (
    (checkIdle x).seq (
    (checkHandshakePositive x).seq (
    (checkHandshakeBound x).seq (
    (checkKeepAlive x).seq (
    (checkMaxData x).seq (
    (checkStreamData x).seq (
    (checkMaxStreams x).seq (
    (checkQueue x).seq (
    (checkFlags x).seq (
    (checkUpdate x).seq (
    (checkSentMin x).seq (
    (checkSentMax x))))))))))))))))))))))

theorem validation_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 24 228 (live6 entry.context) (live64 entry.context)
      (validation (cfg entry.context)) 58 :=
  (checkSize_block h room).seq (
    (checkVersion_block h room).seq (
    (checkKey_block h room).seq (
    (checkConnPositive_block h room).seq (
    (checkConnBound_block h room).seq (
    (checkStreamsPositive_block h room).seq (
    (checkStreamsBound_block h room).seq (
    (checkHeapMinimum_block h room).seq (
    (checkHeapMaximum_block h room).seq (
    (checkPower_block h room).seq (
    (checkIdle_block h room).seq (
    (checkHandshakePositive_block h room).seq (
    (checkHandshakeBound_block h room).seq (
    (checkKeepAlive_block h room).seq (
    (checkMaxData_block h room).seq (
    (checkStreamData_block h room).seq (
    (checkMaxStreams_block h room).seq (
    (checkQueue_block h room).seq (
    (checkFlags_block h room).seq (
    (checkUpdate_block h room).seq (
    (checkSentMin_block h room).seq (
    (checkSentMax_block h room))))))))))))))))))))))

theorem validation_passes (x : Config) : (validation x).passes ↔ valid x := by
  change ((192 ≤ x.size) ∧
    (x.version = 1) ∧
    (x.keyType = 1 ∨ x.keyType = 2) ∧
    (0 < x.connections) ∧
    (x.connections < 2^16) ∧
    (0 < x.streams) ∧
    (x.streams ≤ 2^20) ∧
    (2^16 ≤ x.heapBytes) ∧
    (x.heapBytes ≤ 2^40) ∧
    (x.heapBytes &&& (x.heapBytes - 1) = 0) ∧
    (x.idle < 2^40) ∧
    (0 < x.handshake) ∧
    (x.handshake < 2^40) ∧
    (x.keepAlive < 2^40) ∧
    (x.maxData < 2^60) ∧
    (x.streamData < 2^60) ∧
    (x.maxStreams < 2^60) ∧
    (0 < x.streamQueue) ∧
    (x.flags ≤ 1) ∧
    (x.keyUpdate < 2^23) ∧
    (16 ≤ x.sent) ∧
    (x.sent ≤ 2^16)) ↔ _
  simp only [valid, configPrefix, and_assoc]
  have last (a b c : Prop) : (a ∧ b ∧ c) ↔ (b ∧ c ∧ a) :=
    ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  rw [last (x.keyUpdate < 2^23) (16 ≤ x.sent) (x.sent ≤ 2^16)]

theorem validation_run {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) (s : RAMMachine)
    (start : AtSite entry.context s 24) (regs : live6 entry.context s) :
    ∃ t, BeforeReturn s ((validation (cfg entry.context)).path.map (Action.event entry.context)) t ∧
      t.mem = s.mem ∧ (valid (cfg entry.context) → AtSite entry.context t 228 ∧ live64 entry.context t) ∧
      (¬ valid (cfg entry.context) → AtSite entry.context t 290) := by
  rw [← validation_passes]
  exact (validation_block h room).2 s start regs

end Quic.Layout.RISCV64
