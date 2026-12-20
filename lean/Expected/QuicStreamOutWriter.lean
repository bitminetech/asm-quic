import Expected.QuicStreamOutGate
import Expected.QuicStreamFrameRegions

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

structure Transfer where
  offset : Nat
  count : Nat
  fin : Bool

def writerSite (p : Profile) : Site p := ⟨18,by cases p <;> decide⟩

def writerText (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .frame,(StreamFrame.Registered.fetchImage p).length⟩

structure WriterMap (p : Profile) where
  calls : StreamFrame.Registered.Calls p
  child : StreamFrame.Registered.Callee → Address

def alignedOutput (b : Buffers) (n : Nat) :=
  b.output + BitVec.ofNat 64 (b.q.skip+n - (b.q.skip+n)%8)

def writer {p : Profile} (b : Buffers) (calls : Calls p) (layout : WriterMap p)
    (s : State) (job : Transfer) : StreamFrame.Registered.Buffers :=
  ⟨b.child .frame,childSP p b,continuation (calls (writerSite p)),b.arena,b.stream,
    localPtr p b 0,b.packet,alignedOutput b s.wire.length,localPtr p b 64,b.connOffset,
    request b.q s job.offset job.count job.fin,layout.child⟩

/-- Static linker and text-placement facts for the STREAM writer. The
    scheduler supplies the data and stack for each dynamic request. -/
structure WriterText {p : Profile} (b : Buffers) (calls : Calls p) (layout : WriterMap p) : Prop where
  link : StreamFrame.Registered.Resolved (calls (writerSite p)) layout.calls
  child : ∀ i, layout.child (StreamFrame.Registered.callSite i).kind = (layout.calls i).actualEntry
  valid : (writerText p b).Valid
  stack : (b.stack p).Disjoint (writerText p b)
  packet : b.record.Disjoint (writerText p b)
  wire : b.wire.Disjoint (writerText p b)
  stable : ∀ v, (writerText p b).Contains v → untouched p b v
  separate : (b.code p).Disjoint (writerText p b)
  outside : ∀ k, StreamFrame.Registered.used p k → ¬ (b.code p).Contains (layout.child k)
  childEntry : ∀ k, StreamFrame.Registered.used p k → ¬ (writerText p b).Contains (layout.child k)
  distinct : ∀ i j, StreamFrame.Registered.used p i → StreamFrame.Registered.used p j →
    layout.child i = layout.child j → i = j

end Quic.StreamOut.Registered
