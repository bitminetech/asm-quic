import Expected.QuicConfirmARM64Invocation
import Expected.QuicConfirmDiscard
import Expected.QuicDiscardSpaceARM64Invocation

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

structure DiscardCode {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  text : DiscardText (buffers a) d
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)
  child : DiscardSpace.Machine.ARM64.HasImage (d.load .discard).actualEntry a.initial.mem

end Quic.Confirm.Machine.ARM64
