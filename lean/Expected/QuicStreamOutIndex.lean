import Expected.QuicStreamOutData
import Expected.QuicStreamIndexContract

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def indexOffset : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 32
  | .linuxRV => 112
  | _ => 0

def childSP (p : Profile) (b : Buffers) := b.fp p - BitVec.ofNat 64 p.stack

def tablePtr (b : Buffers) := b.arena + 928
def indexInput (p : Profile) (b : Buffers) := b.fp p + BitVec.ofNat 64 (indexOffset p)
def indexOutput (p : Profile) (b : Buffers) := b.fp p + BitVec.ofNat 64 (indexOffset p + 8)
def indexSite (p : Profile) : Site p := ⟨0,by cases p <;> decide⟩

def indexKey (p : Profile) (b : Buffers) (calls : Calls p) : StreamIndex.Registered.Public :=
  ⟨b.child .index,tablePtr b,indexInput p b,indexOutput p b,childSP p b,
    continuation (calls (indexSite p))⟩

def indexText (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .index,StreamIndex.Registered.fetchExtent p⟩

structure IndexRegion (p : Profile) (b : Buffers) : Prop where
  valid : (indexText p b).Valid
  stack : (b.stack p).Disjoint (indexText p b)
  state : b.state.Disjoint (indexText p b)
  wire : b.wire.Disjoint (indexText p b)
  record : b.record.Disjoint (indexText p b)
  counts : b.counts.Disjoint (indexText p b)

end Quic.StreamOut.Registered
