import Expected.QuicOnAckRISCV64Machine
import Proofs.QuicOnAckRISCV64TraceEqual
import Proofs.QuicOnAckClaim
import Proofs.QuicRingTidyRVRegistered

noncomputable section
namespace Quic.OnAck.RISCV64
open Quic.Baseline (Equal)
open Quic.OnAck.Registered
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxHeartbeats 800000
set_option maxRecDepth 50000

theorem childProof : contracts := by
  exact ⟨Space.RISCV64.linux_equal,
      RecordAt.RISCV64.linux_equal,
      RecordGone.RISCV64.linux_equal,
      RTTSample.RISCV64.linux_equal,
      DetectLoss.Machine.RISCV64.linux_equal,
      CCAckedRFC.RISCV64.linux_equal,
      RingTidy.Registered.linuxRV64_equal,
      SetLossTimer.RFC9002.RISCV64.linux_baseline_equal⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ (childProof)
  · intro l g e
    change Guest at g
    change Loaded l g.call ∧ Nonempty (Code g.call) ∧
      g.batch.Valid .linuxRV g.call.b (original g.call) g.loss at e
    obtain ⟨ok,⟨code⟩,data⟩ := e
    obtain ⟨_,t,h⟩ := total ok code g.gone g.detect g.batch data
    exact ⟨t,h.run,h.unique⟩
  · intro l g t e ret
    change Guest at g
    change RAMMachine at t
    change Loaded l g.call ∧ Nonempty (Code g.call) ∧
      g.batch.Valid .linuxRV g.call.b (original g.call) g.loss at e
    obtain ⟨ok,⟨code⟩,data⟩ := e
    obtain ⟨es,v,h⟩ := total ok code g.gone g.detect g.batch data
    have eq := h.unique t ret
    subst t
    obtain ⟨out,result,abi,status,keep⟩ := h.effect
    exact ⟨ok.geometry,⟨es,h.fetched,h.bound⟩,abi,status,
      ⟨out,result,Batch.commit data ok.geometry result,keep⟩,
      ⟨data,fun nz => (data.2 nz).account ok.geometry⟩,h.frame⟩
  · intro l left t l' right u e h e' h' vis
    change Guest at left right
    change RAMMachine at t u
    obtain ⟨a,y,env,d,x⟩ := left
    obtain ⟨a',y',env',d',x'⟩ := right
    change Loaded l a ∧ Nonempty (Code a) ∧
      d.Valid .linuxRV a.b (original a) x at e
    change Loaded l' a' ∧ Nonempty (Code a') ∧
      d'.Valid .linuxRV a'.b (original a') x' at e'
    change a.b = a'.b ∧ d = d' ∧
      (d.q.count ≠ 0 → d.Agrees .linuxRV a.b (original a) (original a') x x') at vis
    obtain ⟨eq,rfl,agree⟩ := vis
    obtain ⟨ok,⟨code⟩,data⟩ := e
    obtain ⟨ok',⟨code'⟩,data'⟩ := e'
    obtain ⟨es,v,one⟩ := total ok code y env d data
    obtain ⟨fs,w,two⟩ := total ok' code' y' env' d data'
    have ev := one.unique t h
    have ew := two.unique u h'
    subst t u
    obtain ⟨_,_,_,status,_⟩ := one.effect
    obtain ⟨_,_,_,status',_⟩ := two.effect
    have same := Shown.equal eq data agree one.shown two.shown
    exact ⟨es,fs,one.fetched,two.fetched,Eq.trans (show v.regs.get? .x10 = some 0 from status)
      (show w.regs.get? .x10 = some 0 from status').symm,same⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.OnAck.RISCV64
