import Expected.QuicStreamDropWindow
import Expected.QuicStreamDropX86
import Expected.QuicStreamDropRxX86
import Expected.QuicHeapFreeX86

namespace Quic.StreamDrop.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDrop.Registered

/-- Additional loading and memory grants for the nested receive path. -/
structure Access {os : OS} (l : Load os.profile) (a : Invocation os) (d : Links os.profile) : Prop where
  dispatch : Dispatch l (buffers a) d a.initial.mem.read
  receiverCode : readsImage a.initial.mem.read d.receiver.actualEntry StreamDropRx.Registered.x86Image
  codeExecutable : ∀ v, ((receiveBuffers os.profile (buffers a)).code os.profile).Contains v ∨
    ((receiveBuffers os.profile (buffers a)).callee os.profile).Contains v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical (continuation d.receiver) = true
  readable : ∀ v, (receiveBuffers os.profile (buffers a)).stateRegion.Contains v ∨ (receiveBuffers os.profile (buffers a)).offsetRegion.Contains v ∨
    ((receiveBuffers os.profile (buffers a)).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, (receiveBuffers os.profile (buffers a)).stateRegion.Contains v ∨
    ((receiveBuffers os.profile (buffers a)).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true

end Quic.StreamDrop.X86_64
