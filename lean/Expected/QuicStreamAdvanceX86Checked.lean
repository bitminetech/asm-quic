import Expected.QuicStreamAdvanceX86Full
import Expected.QuicStreamAdvanceX86Services

namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

/-- Every segment retires wrapper instructions only, or is a complete
    registered leaf execution with the concrete load and borrowed regions. -/
inductive Checked {os : OS} (a : Invocation os) (d : Load os.profile) :
    List Event → Cpu → Cpu → Prop where
  | straight {es s t}
      (path : Steps (buffers a).entry (buffers a).heapEntry es s t)
      (localPC : ∀ ev ∈ es, ((buffers a).code os.profile).Contains ev.pc) :
      Checked a d es s t
  | release {es t} (c : Quic.HeapFree.X86_64.Invocation)
      (extent : c.extent = a.extent)
      (reads : c.readable = a.readable) (writes : c.writable = a.writable) (exec : c.executable = a.executable)
      (state : c.initial.regs.rdi = (buffers a).state)
      (request : c.initial.regs.rsi = (buffers a).sp - 24)
      (entry : Quic.HeapFree.X86_64.LoadedEntry a.callee c)
      (path : Quic.HeapFree.X86_64.Steps a.callee.actualEntry es c.initial t)
      (back : t.rip = Quic.HeapFree.Registered.returnPC a.callee) :
      Checked a d es c.initial t
  | remove {s t es}
      (station : Quic.RangesRemove.X86_64.OS) (same : os.profile = station.profile)
      (entry : Quic.RangesRemove.X86_64.LoadedEntry station (same ▸ d) s)
      (state : s.regs.rdi = (buffers a).state +
        BitVec.ofNat 64 (ranges (offsetWord (bytes a.initial.mem) (buffers a))))
      (request : s.regs.rsi = (buffers a).sp - 24)
      (path : Quic.RangesRemove.X86_64.Traced d.actualEntry es s t)
      (exactTrace : es = Quic.RangesRemove.X86_64.callTrace d.actualEntry s)
      (back : t.rip = Quic.RangesRemove.Registered.returnPC d) :
      Checked a d (es.map (removeEvent d.actualEntry)) s t
  | append {s u t xs ys} (left : Checked a d xs s u) (right : Checked a d ys u t) :
      Checked a d (xs ++ ys) s t

end Quic.StreamAdvance.X86_64
