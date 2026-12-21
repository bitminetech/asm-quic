import Expected.QuicStreamTellRoomCall
import Expected.QuicStreamTellX86Platform
import Requirements.QuicRoomX86_64Equal

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def roomOS : OS → Room.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def roomLoad {os : OS} (l : Load os.profile) : Load (roomOS os).profile := by
  cases os <;> exact l

def roomRaw {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  Room.X86_64.runFetched l.actualEntry s 9 = some t

abbrev RoomCall {os : OS} (l : Load os.profile) (s : Cpu) (es : List TraceEvent) (t : Cpu) :=
  RoomRun (Room.X86_64.registered (roomOS os)) (roomLoad l) s es t

def roomWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : RoomLog) : Prop :=
  ∃ (i : Fin 5), RoomCall (a.calls (roomSite os.profile i)) s es t ∧
    (Room.X86_64.registered (roomOS os)).publicKey (roomLoad (a.calls (roomSite os.profile i))) s =
      roomKey os.profile a.b a.calls i

def roomChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withRoom rest (roomRaw (a.calls (roomSite os.profile 0))) (roomWitness a)

end Quic.StreamTell.X86_64
