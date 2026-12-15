import Expected.QuicStreamDropWindow
import Expected.QuicStreamDropARM64
import Expected.QuicStreamDropRxARM64
import Expected.QuicHeapFreeARM64

namespace Quic.StreamDrop.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDrop.Registered

/-- Additional loading and memory grants for the nested receive path. -/
structure Access {os : OS} (l : Load os.profile) (a : Invocation os) (d : Links os.profile) : Prop where
  dispatch : Dispatch l (buffers a) d a.initial.mem.read8
  receiverCode : StreamDropRx.ARM64.HasImage d.receiver.actualEntry a.initial.mem
  readable : ∀ v n, inside (receiveBuffers os.profile (buffers a)).stateRegion v n ∨ inside (receiveBuffers os.profile (buffers a)).offsetRegion v n ∨
    inside ((receiveBuffers os.profile (buffers a)).stackRead os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside (receiveBuffers os.profile (buffers a)).stateRegion v n ∨
    inside ((receiveBuffers os.profile (buffers a)).stackWrite os.profile) v n → a.initial.mem.canWrite v n = true

end Quic.StreamDrop.ARM64
