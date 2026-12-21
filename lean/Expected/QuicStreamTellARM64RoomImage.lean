import Expected.QuicStreamTellARM64RoomCall

namespace Quic.StreamTell.ARM64
open Arm64
open Quic.Baseline Quic.StreamTell.Registered

def roomCode (b : Buffers) : Region :=
  ⟨b.child .room,Room.ARM64.imageBytes.length⟩

structure RoomImage {os : OS} (a : Invocation os) : Prop where
  valid : (roomCode a.b).Valid
  protectedData : ∀ v, (roomCode a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (roomCode a.b)
  image : ∀ m : Memory,
    (∀ v, (roomCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Room.ARM64.HasImage (a.b.child .room) m

end Quic.StreamTell.ARM64
