import Expected.QuicStreamTellRoomCall
import Expected.QuicStreamTellARM64Platform
import Requirements.QuicRoomARM64Equal

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def roomOS : OS → Room.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def roomLoad {os : OS} (l : Load os.profile) : Load (roomOS os).profile := by
  cases os <;> exact l

def roomRaw {os : OS} (l : Load os.profile) (s t : Arm64.State) : Prop :=
  Room.ARM64.CountedSteps (Room.ARM64.program l.actualEntry) 10 s t

abbrev RoomCall {os : OS} (l : Load os.profile) (s : Arm64.State) (es : List Room.Registered.TraceEvent) (t : Arm64.State) :=
  RoomRun (Room.ARM64.registered (roomOS os)) (roomLoad l) s es t

def roomWitness {os : OS} (a : Invocation os) (s t : Arm64.State) (es : RoomLog) : Prop :=
  ∃ (i : Fin 5), RoomCall (a.calls (roomSite os.profile i)) s es t ∧
    (Room.ARM64.registered (roomOS os)).publicKey (roomLoad (a.calls (roomSite os.profile i))) s =
      roomKey os.profile a.b a.calls i

def roomChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withRoom rest (roomRaw (a.calls (roomSite os.profile 0))) (roomWitness a)

end Quic.StreamTell.ARM64
