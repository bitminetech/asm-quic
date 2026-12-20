import Expected.QuicAppFramesGate
import Expected.QuicStreamOutRegions
import Expected.QuicStreamOutWriter

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def writerOffset (p : Profile) := p.stack

def writerSite (p : Profile) : Site p := ⟨18,by cases p <;> decide⟩

def writerText (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .stream,(StreamOut.Registered.fetchImage p).length⟩

structure WriterMap (p : Profile) where
  lower : StreamOut.Registered.WriterMap p
  calls : StreamOut.Registered.Calls p
  child : StreamOut.Registered.Callee → Address

def alignedOutput (b : Buffers) (n : Nat) :=
  b.output + BitVec.ofNat 64 (b.q.skip+n - (b.q.skip+n)%8)

def writer {p : Profile} (b : Buffers) (calls : Calls p) (layout : WriterMap p)
    (s : State) (job : Stream) : StreamOut.Registered.Buffers :=
  ⟨b.child .stream,childSP p b,continuation (calls (writerSite p)),b.arena,
    localPtr p b (writerOffset p),b.packet,alignedOutput b s.wire.length,
    localPtr p b (writerOffset p + 40),b.connOffset,b.table,b.streamOffset job.source.slot,
    source b.q s job,job.flags,job.losses,s.gate,layout.child⟩

/-- Static linker and text-placement facts for the stream scheduler. The
    application writer supplies the data and stack for each dynamic request. -/
structure WriterText {p : Profile} (b : Buffers) (calls : Calls p) (layout : WriterMap p) : Prop where
  link : StreamOut.Registered.Resolved (calls (writerSite p)) layout.calls
  child : ∀ i, layout.child (StreamOut.Registered.callSite i).kind = (layout.calls i).actualEntry
  valid : (writerText p b).Valid
  stack : (b.stack p).Disjoint (writerText p b)
  state : b.state.Disjoint (writerText p b)
  packet : b.record.Disjoint (writerText p b)
  wire : b.wire.Disjoint (writerText p b)
  stable : ∀ v, (writerText p b).Contains v → untouched p b v
  separate : (b.code p).Disjoint (writerText p b)
  outside : ∀ k, StreamOut.Registered.used p k → ¬ (b.code p).Contains (layout.child k)
  childEntry : ∀ k, StreamOut.Registered.used p k → ¬ (writerText p b).Contains (layout.child k)
  distinct : ∀ i j, StreamOut.Registered.used p i → StreamOut.Registered.used p j →
    layout.child i = layout.child j → i = j

end Quic.AppFrames.Registered
