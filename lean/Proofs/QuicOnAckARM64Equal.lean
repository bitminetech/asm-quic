import Expected.QuicOnAckARM64Machine
import Proofs.QuicOnAckARM64TraceEqual
import Proofs.QuicOnAckClaim
import Proofs.QuicRingTidyARM64Registered

noncomputable section
namespace Quic.OnAck.ARM64
open Quic.Baseline (Equal)
open Quic.OnAck.Registered
open Arm64

set_option maxHeartbeats 800000
set_option maxRecDepth 50000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Space.ARM64.linux_equal,
      RecordAt.ARM64.linux_equal,
      RecordGone.ARM64.linux_equal,
      RTTSample.ARM64.linux_equal,
      DetectLoss.Machine.ARM64.linux_equal,
      CCAckedRFC.ARM64.linux_equal,
      RingTidy.Registered.linuxArm64_equal,
      SetLossTimer.RFC9002.ARM64.linux_baseline_equal⟩
  | windows => exact ⟨Space.ARM64.windows_equal,
      RecordAt.ARM64.windows_equal,
      RecordGone.ARM64.windows_equal,
      RTTSample.ARM64.windows_equal,
      DetectLoss.Machine.ARM64.windows_equal,
      CCAckedRFC.ARM64.windows_equal,
      RingTidy.Registered.windowsArm64_equal,
      SetLossTimer.RFC9002.ARM64.windows_baseline_equal⟩
  | macos => exact ⟨Space.ARM64.macos_equal,
      RecordAt.ARM64.macos_equal,
      RecordGone.ARM64.macos_equal,
      RTTSample.ARM64.macos_equal,
      DetectLoss.Machine.ARM64.macos_equal,
      CCAckedRFC.ARM64.macos_equal,
      RingTidy.Registered.macosArm64_equal,
      SetLossTimer.RFC9002.ARM64.macos_baseline_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    change Guest os at g
    change Loaded l g.call ∧ Nonempty (Code g.call) ∧
      g.batch.Valid os.profile g.call.b (original g.call) g.loss at e
    obtain ⟨ok,⟨code⟩,data⟩ := e
    obtain ⟨_,t,h⟩ := total ok code g.gone g.detect g.batch data
    exact ⟨t,h.run,h.unique⟩
  · intro l g t e ret
    change Guest os at g
    change Arm64.State at t
    change Loaded l g.call ∧ Nonempty (Code g.call) ∧
      g.batch.Valid os.profile g.call.b (original g.call) g.loss at e
    obtain ⟨ok,⟨code⟩,data⟩ := e
    obtain ⟨es,v,h⟩ := total ok code g.gone g.detect g.batch data
    have eq := h.unique t ret
    subst t
    obtain ⟨out,result,abi,status,_,keep⟩ := h.effect
    exact ⟨ok.geometry,⟨es,h.fetched,h.bound⟩,abi,congrArg some status,
      ⟨out,result,Batch.commit data ok.geometry result,keep⟩,
      ⟨data,fun nz => (data.2 nz).account ok.geometry⟩,h.frame⟩
  · intro l left t l' right u e h e' h' vis
    change Guest os at left right
    change Arm64.State at t u
    obtain ⟨a,y,env,d,x⟩ := left
    obtain ⟨a',y',env',d',x'⟩ := right
    change Loaded l a ∧ Nonempty (Code a) ∧
      d.Valid os.profile a.b (original a) x at e
    change Loaded l' a' ∧ Nonempty (Code a') ∧
      d'.Valid os.profile a'.b (original a') x' at e'
    change a.b = a'.b ∧ d = d' ∧
      (d.q.count ≠ 0 → d.Agrees os.profile a.b (original a) (original a') x x') at vis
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
    exact ⟨es,fs,one.fetched,two.fetched,congrArg some (status.trans status'.symm),same⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.OnAck.ARM64
