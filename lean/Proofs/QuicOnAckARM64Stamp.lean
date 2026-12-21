import Proofs.QuicOnAckARM64Fresh

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.StreamFree.Registered (written subinside)
variable {t : Bytes}

theorem saveTime (g : Geometry os.profile a.b)
    (bank : Installed os.profile a.b u t (localSlots a q k m z))
    (w : Address) :
    Installed os.profile a.b u (written t (cell os.profile a.b 0) w)
      (localSlots a q k m (z.remember w)) := by
  have base : Installed os.profile a.b u t (stageSlots a q k m z.flags) := by
    cases z with
    | mk flags stamp =>
      cases stamp
      · exact bank
      exact bank.drop
  exact base.push g (i := 0) (w := w)
    (by cases os <;> decide) (by decide) (by simp [stageSlots,frozen,saved]) rfl

end Quic.OnAck.ARM64
