import Proofs.QuicStreamTellRoom
import Expected.QuicStreamTellARM64RoomCall
import Proofs.QuicRoomARM64

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem roomEqual (os : OS) : Equal (Room.ARM64.registered (roomOS os)).Requirements := by
  cases os with
  | linux => exact Room.ARM64.linux_equal
  | macos => exact Room.ARM64.macos_equal
  | windows => exact Room.ARM64.windows_equal




private theorem room_step_unique {base : BitVec 64} {s a b : Arm64.State}
    (first : Arm64.Step (Room.ARM64.program base) s a) (second : Arm64.Step (Room.ARM64.program base) s b) : a = b := by
  have unhooked : (Room.ARM64.program base).externAt? s.pc = none := rfl
  cases first <;> cases second <;> simp_all

private theorem room_counted_unique {base : BitVec 64} {n : Nat} {s a b : Arm64.State}
    (first : Room.ARM64.CountedSteps (Room.ARM64.program base) n s a) (second : Room.ARM64.CountedSteps (Room.ARM64.program base) n s b) : a = b := by
  induction first generalizing b with
  | zero => cases second; rfl
  | next one _ ih =>
    cases second with
    | next other rest =>
      cases room_step_unique one other
      exact ih rest


variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}

theorem roomUnique (first : roomRaw l s t) (second : roomRaw l s u) : t = u :=
  room_counted_unique first second

theorem roomTotal
    (start : (Room.ARM64.registered (roomOS os)).admitted (roomLoad l) s) :
    ∃ es t, RoomCall l s es t ∧ roomRaw l s t := by
  obtain ⟨es,t,run⟩ := RoomRun.total (roomEqual os) start
  exact ⟨es,t,run,by cases os <;> exact run.ran.1⟩

end Quic.StreamTell.ARM64
