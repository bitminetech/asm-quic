import Proofs.QuicStreamTellRoom
import Expected.QuicStreamTellRISCV64RoomCall
import Proofs.QuicRoomRISCV64

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000



variable {l : Load .linuxRV} {s t u : RAMMachine}

theorem roomUnique (first : roomRaw l s t) (second : roomRaw l s u) : t = u :=
  by
    unfold roomRaw at first second
    rw [first] at second
    cases second
    rfl

theorem roomTotal {ctx : Room.RISCV64.Context} (start : Room.RISCV64.LoadedEntry l ⟨ctx,s⟩) :
    ∃ es t, RoomCall l ctx s es t ∧ roomRaw l s t := by
  obtain ⟨es,⟨c,t⟩,run⟩ := RoomRun.total (l := l) (s := ⟨ctx,s⟩)
    (m := Room.RISCV64.registered) Room.RISCV64.linux_equal start
  have eq : c = ctx := run.ran.1
  subst c
  exact ⟨es,t,run,run.ran.2.1⟩

end Quic.StreamTell.RISCV64
