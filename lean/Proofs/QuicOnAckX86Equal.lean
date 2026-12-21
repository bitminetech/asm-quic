import Expected.QuicOnAckX86Machine
import Proofs.QuicOnAckX86TraceEqual
import Proofs.QuicOnAckClaim
import Proofs.QuicRingTidyX86Registered

noncomputable section
namespace Quic.OnAck.X86_64
open Quic.Baseline (Equal)
open Quic.OnAck.Registered
open X86

set_option maxHeartbeats 800000
set_option maxRecDepth 50000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Space.X86_64.linux_equal,
      RecordAt.X86_64.linux_equal,
      RecordGone.X86_64.linux_equal,
      RTTSample.X86_64.linux_equal,
      DetectLoss.Machine.X86_64.linux_equal,
      CCAckedRFC.X86_64.linux_equal,
      RingTidy.Registered.linuxX86_equal,
      SetLossTimer.RFC9002.X86_64.linux_baseline_equal⟩
  | windows => exact ⟨Space.X86_64.windows_equal,
      RecordAt.X86_64.windows_equal,
      RecordGone.X86_64.windows_equal,
      RTTSample.X86_64.windows_equal,
      DetectLoss.Machine.X86_64.windows_equal,
      CCAckedRFC.X86_64.windows_equal,
      RingTidy.Registered.windowsX86_equal,
      SetLossTimer.RFC9002.X86_64.windows_baseline_equal⟩
  | macos => exact ⟨Space.X86_64.macos_equal,
      RecordAt.X86_64.macos_equal,
      RecordGone.X86_64.macos_equal,
      RTTSample.X86_64.macos_equal,
      DetectLoss.Machine.X86_64.macos_equal,
      CCAckedRFC.X86_64.macos_equal,
      RingTidy.Registered.macosX86_equal,
      SetLossTimer.RFC9002.X86_64.macos_baseline_equal⟩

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
    change Cpu at t
    change Loaded l g.call ∧ Nonempty (Code g.call) ∧
      g.batch.Valid os.profile g.call.b (original g.call) g.loss at e
    obtain ⟨ok,⟨code⟩,data⟩ := e
    obtain ⟨es,v,h⟩ := total ok code g.gone g.detect g.batch data
    have eq := h.unique t ret
    subst t
    obtain ⟨out,result,abi,status,keep⟩ := h.effect
    exact ⟨ok.geometry,⟨es,h.fetched,h.bound⟩,abi,congrArg some status,
      ⟨out,result,Batch.commit data ok.geometry result,keep⟩,
      ⟨data,fun nz => (data.2 nz).account ok.geometry⟩,h.frame⟩
  · intro l left t l' right u e h e' h' vis
    change Guest os at left right
    change Cpu at t u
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

end Quic.OnAck.X86_64
