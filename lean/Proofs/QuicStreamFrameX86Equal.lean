import Expected.QuicStreamFrameX86Machine
import Proofs.QuicStreamFrameLinked
import Proofs.QuicStreamFrameClaim
import Proofs.QuicStreamFrameX86Complete
import Proofs.QuicMayElicitX86Baseline
import Proofs.QuicVputX86_64Baseline
import Proofs.QuicVput2X86Baseline
import Proofs.QuicStreamReadX86Equal
import Proofs.QuicAddRefX86_64Equal
import Proofs.QuicElicitX86Baseline

noncomputable section
namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline (Equal)
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨Quic.MayElicit.X86Frame.linux_equal,Quic.Vput.X86_64.linux_equal,
      Quic.Vput2.X86_64.linux_equal,Quic.StreamRead.X86_64.linux_equal,
      Quic.AddRef.X86_64.linux_equal,Quic.Elicit.X86_64.linux_equal⟩
  | windows => exact ⟨Quic.MayElicit.X86Frame.windows_equal,Quic.Vput.X86_64.windows_equal,
      Quic.Vput2.X86_64.windows_equal,Quic.StreamRead.X86_64.windows_equal,
      Quic.AddRef.X86_64.windows_equal,Quic.Elicit.X86_64.windows_equal⟩
  | macos => exact ⟨Quic.MayElicit.X86Frame.macos_equal,Quic.Vput.X86_64.macos_equal,
      Quic.Vput2.X86_64.macos_equal,Quic.StreamRead.X86_64.macos_equal,
      Quic.AddRef.X86_64.macos_equal,Quic.Elicit.X86_64.macos_equal⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    change Loaded l g.invocation at e
    obtain ⟨_,_,⟨t,h⟩,_⟩ := singleRun e g.images
    exact ⟨t,h.first,h.unique⟩
  · intro l g t e run
    change Loaded l g.invocation at e
    obtain ⟨_,_,⟨u,h⟩,bound⟩ := singleRun e g.images
    have eq := h.unique t run
    subst t
    exact ⟨e.geometry,⟨_,h.route,bound⟩,h.abi,(congrArg some h.value),h.effect⟩
  · intro l g t k d u e run f run' vis
    change Guest os at g d
    obtain ⟨a,r,i⟩ := g
    obtain ⟨b,q,j⟩ := d
    change Loaded l a at e
    change Loaded k b at f
    obtain ⟨same,layout,links,agree⟩ := vis
    change r = q at same
    subst q
    obtain ⟨log,x,y,left,right,pub⟩ := pairedRuns e f i j layout links agree
    have eq := left.unique t run
    have eq' := right.unique u run'
    subst t u
    obtain ⟨code,report,packet⟩ := pub.metadata
    have val := congrArg (fun n => some (BitVec.ofNat 64 n)) code
    exact ⟨log,log,left.route,right.route,
      (congrArg some left.value).trans (val.trans (congrArg some right.value).symm),report,packet,rfl⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.StreamFrame.X86_64
