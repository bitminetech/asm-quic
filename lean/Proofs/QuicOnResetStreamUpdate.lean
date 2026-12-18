import Proofs.QuicOnResetStreamValues

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.PeerStream.Registered (Agree)
open Quic.RxLimits (address)

set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

variable {p : Profile} {b : Buffers} {m mem : Bytes} {x v : Address}
variable (r : Resources b m)

theorem codeRead (g : Geometry p b) (h : InputSame b mem m) :
    wordAt mem (b.request + 16) = codeWord r := by
  have k := h.read g 16 (by decide)
  rw [r.value] at k
  exact k

theorem sizeRead (g : Geometry p b) (h : InputSame b mem m) :
    wordAt mem (b.request + 24) = sizeWord r := by
  have k := h.read g 24 (by decide)
  rw [r.finalSize] at k
  exact k

theorem Geometry.sizeCell (g : Geometry p b) : LimitCell b.input (b.request+24) :=
  limitCell g.event (v := b.request) (n := 40) ⟨Nat.le_refl _,Nat.le_refl _⟩
    g.requestAlign 24 (by decide) (by decide)

variable (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
include g nz

theorem updateAgree (o : Owned r) (ok : (creditResult r).decision = .accepted)
    (same : Agree b.extent (view mem b.state) (creditArena r)) :
    Agree b.extent (view (updated r mem) b.state)
      (update (resolved r) (conn r) r.errorCode r.size) := by
  have first := putField r (field r g nz 56 (by decide) (by decide)) same (codeWord r)
  have second := writeAgree (b := b) first (totalPos r g nz) (newTotal r)
  have third := writeAgree (b := b) second (deliveredPos r g nz) (sizeWord r)
  have last := putField r (field r g nz 48 (by decide) (by decide)) third (notify r)
  rw [codeNat,totalNat r o nz ok,show (sizeWord r).toNat = r.size.val from sizeNat r] at last
  unfold update
  dsimp only
  change Agree _ _ ((Write.mk _ _ (resetFlags (BitVec.ofNat 64
    (readLE (creditArena r) (StreamDrop.flagsField (resolved r).offset) 8))).toNat).apply _)
  rw [flagValue r nz]
  exact last

theorem preserves {region : Region} (dis : b.arena.Disjoint region)
    (slot : inside region x 8) (buf : Bytes) :
    wordAt (updated r buf) x = wordAt buf x := by
  unfold updated withSize withTotal withCode
  rw [arena_preserves (field r g nz 48 (by decide) (by decide)).scope dis slot,
    arena_preserves (deliveredCell r g nz).hit dis slot,
    arena_preserves (totalCell r g nz).hit dis slot,
    arena_preserves (field r g nz 56 (by decide) (by decide)).scope dis slot]

end Quic.OnResetStream.Registered
