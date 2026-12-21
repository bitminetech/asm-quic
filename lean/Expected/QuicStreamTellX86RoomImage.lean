import Expected.QuicStreamTellX86RoomCall

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered

def roomCode (b : Buffers) : Region :=
  ⟨b.child .room,Room.X86_64.byteImage.length⟩

structure RoomImage {os : OS} (a : Invocation os) : Prop where
  valid : (roomCode a.b).Valid
  protectedData : ∀ v, (roomCode a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (roomCode a.b)
  executable : ∀ v, (roomCode a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (roomCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    Room.X86_64.memoryImage (a.b.child .room) m = Room.X86_64.byteImage

end Quic.StreamTell.X86_64
