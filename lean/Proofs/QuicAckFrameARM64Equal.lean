import Proofs.QuicAckFrameClaim
import Expected.QuicAckFrameARM64Machine
import Proofs.QuicVputARM64Baseline
import Proofs.QuicAckFrameARM64Prices

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)

theorem childProofs (os : OS) : contracts os := by
  cases os with
  | linux => exact Vput.ARM64.linux_equal
  | windows => exact Vput.ARM64.windows_equal
  | macos => exact Vput.ARM64.macos_equal

theorem sameHistory (p : Profile) {b d : Buffers} {x y : Input} (hx : Valid x) (hy : Valid y)
    (hb : b = d) (hj : x = y) : history p b hx = history p d hy := by
  subst d y
  rfl

theorem finished {g : Guest os} (e : Admitted l g)
    (h : (registered os).returned g t) :
    Completed g.call g.env g.job e.2.valid t := by
  obtain ⟨u,c⟩ := executeFrame e.1 g.env e.2
  have eq := (c.returned e.1).2 t h
  exact eq ▸ c

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProofs os)
  · intro l g e
    have e : Admitted l g := e
    obtain ⟨t,c⟩ := executeFrame e.1 g.env e.2
    exact ⟨t,c.returned e.1⟩
  · intro l g t e run
    have e : Admitted l g := e
    have c := finished e run
    exact ⟨e.1.geometry,e.2,_,c.walk,bounded os.profile g.call.b e.2.valid⟩
  · intro l g t e run
    have c := finished e run
    obtain ⟨_,done⟩ := c.saved
    exact ⟨congrArg some done.status,c.reported,done.abi,done.frame.outside⟩
  · intro l g t k h u e run f run' visible
    have e : Admitted l g := e
    have f : Admitted k h := f
    have c := finished e run
    have d := finished f run'
    exact ⟨_,_,c.walk,d.walk,
      sameHistory os.profile e.2.valid f.2.valid visible.1 visible.2⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.AckFrame.ARM64
