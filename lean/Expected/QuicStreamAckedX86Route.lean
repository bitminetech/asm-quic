import Expected.QuicStreamAckedX86Insert
import Expected.QuicStreamAckedPart


namespace Quic.StreamAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered


/-- A segment ending at the first call to stream advancement can visit
    either or both range-insertion sites. Each visit carries its invocation. -/
inductive Route {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) :
    List Part → Cpu → Cpu → Prop where
  | straight {es s t}
      (run : Steps (buffers a).entry es s t)
      (scope : ∀ ev ∈ es, allowed os.profile (buffers a) ev) :
      Route a d (localLog es) s t
  | child {es s t} (b : Bool)
      (run : InsertRun (insertModel os) (d.load (addSite b)) s es t) :
      Route a d (es.map Part.range) s t
  | append {s u t xs ys} (left : Route a d xs s u) (right : Route a d ys u t) :
      Route a d (xs ++ ys) s t

end Quic.StreamAcked.X86_64
