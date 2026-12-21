import Proofs.QuicStreamTellRoom
import Expected.QuicStreamTellX86RoomCall
import Proofs.QuicRoomX86_64

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem roomEqual (os : OS) : Equal (Room.X86_64.registered (roomOS os)).Requirements := by
  cases os with
  | linux => exact Room.X86_64.linux_equal
  | macos => exact Room.X86_64.macos_equal
  | windows => exact Room.X86_64.windows_equal



variable {os : OS} {l : Load os.profile} {s t u : Cpu}

theorem roomUnique (first : roomRaw l s t) (second : roomRaw l s u) : t = u :=
  Option.some.inj (first.symm.trans second)

theorem roomTotal
    (start : (Room.X86_64.registered (roomOS os)).admitted (roomLoad l) s) :
    ∃ es t, RoomCall l s es t ∧ roomRaw l s t := by
  obtain ⟨es,t,run⟩ := RoomRun.total (roomEqual os) start
  exact ⟨es,t,run,by cases os <;> exact run.ran.1⟩

end Quic.StreamTell.X86_64
