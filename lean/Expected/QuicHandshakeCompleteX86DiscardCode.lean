import Expected.QuicHandshakeCompleteX86Invocation
import Expected.QuicHandshakeCompleteDiscard
import Expected.QuicDiscardSpaceX86Invocation

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)

structure DiscardCode {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  text : DiscardText (buffers a) d
  child : DiscardSpace.Registered.readsImage a.initial.mem.read (d.load .discard).actualEntry DiscardSpace.Registered.x86Image
  executable : ∀ v, ((discardBuffers (buffers a) d).code os.profile).Contains v → a.executable v ∧ canonical v = true

end Quic.HandshakeComplete.Machine.X86_64
