import Expected.QuicOnAckRound
import Expected.QuicRecordGonePublic

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring)
structure GoneInput (p : Profile) (b : Buffers) (off : Nat) (m orig : Bytes) : Prop where
  arena : RecordGone.Same b.extent (arenaBytes b orig) (arenaBytes b m)
  request : RecordGone.request (RecordGone.Registered.requestBytes orig (goneBuffers p b)) =
    ⟨b.conn,off,true⟩

/-- Compare only the child contract's declared public projections after
    corresponding prefixes of the portable record transitions. -/
def GoneAgrees (p : Profile) (b : Buffers) (off : Nat) (m u : Bytes) :=
  ∀ x y, GoneInput p b off m x → GoneInput p b off u y →
    RecordGone.Registered.Agrees p x (goneBuffers p b) y (goneBuffers p b)

def SameCalls (p : Profile) (b : Buffers) (q : Request) (rs : List Range) (r : Ring)
    (rows : List Receipt) (m u : Bytes) :=
  ∀ i row left right, Retiring b q rs r rows m i left → Retiring b q rs r rows u i right →
    rows[i]? = some row → row.newly q.space rs →
    GoneAgrees p b (r.slot i) (markSlot b r i row left) (markSlot b r i row right)

end Quic.OnAck.Registered
