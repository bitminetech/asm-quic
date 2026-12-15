import Expected.QuicStreamAdvanceARM64Full
import Expected.QuicStreamAdvanceARM64Services

namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

/-- Every segment retires wrapper instructions only, or is a complete
    registered leaf execution with the concrete load and borrowed regions. -/
inductive Checked {os : OS} (a : Invocation os) (d : Load os.profile) :
    List Event → State → State → Prop where
  | straight {es s t}
      (path : Steps (buffers a).entry (buffers a).heapEntry es s t)
      (localPC : ∀ ev ∈ es, ((buffers a).code os.profile).Contains ev.pc) :
      Checked a d es s t
  | release {es t} (c : Quic.HeapFree.ARM64.Invocation)
      (extent : c.extent = a.extent)
      (state : reg c.initial 0 = (buffers a).state)
      (request : reg c.initial 1 = (buffers a).sp - 16)
      (entry : Quic.HeapFree.ARM64.LoadedEntry a.callee c)
      (path : Quic.HeapFree.ARM64.Steps a.callee.actualEntry es c.initial t)
      (back : t.pc = Quic.HeapFree.Registered.returnPC a.callee) :
      Checked a d es c.initial t
  | remove {s t es}
      (station : Quic.RangesRemove.ARM64.OS) (same : os.profile = station.profile)
      (entry : Quic.RangesRemove.ARM64.LoadedEntry station (same ▸ d) s)
      (state : reg s 0 = (buffers a).state +
        BitVec.ofNat 64 (ranges (offsetWord (bytes a.initial.mem) (buffers a))))
      (request : reg s 1 = (buffers a).sp - 16)
      (path : Quic.RangesRemove.ARM64.Traced d.actualEntry es s t)
      (exactTrace : es = Quic.RangesRemove.ARM64.callTrace d.actualEntry s)
      (back : t.pc = Quic.RangesRemove.Registered.returnPC d) :
      Checked a d (es.map (removeEvent d.actualEntry)) s t
  | append {s u t xs ys} (left : Checked a d xs s u) (right : Checked a d ys u t) :
      Checked a d (xs ++ ys) s t

end Quic.StreamAdvance.ARM64
