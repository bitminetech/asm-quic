import Expected.QuicRefAckedARM64StreamEnv
import Expected.QuicRefAckedARM64FindRaw
import Expected.QuicRefAckedARM64MarkEnv
import Expected.QuicRefAckedARM64RawChild
import Expected.QuicRefAckedARM64Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedARM64Execution

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

variable {os : OS} {l : Load os.profile}



structure Deployment (l : Load os.profile) (a : Invocation os) where
  calls : Children l
  links : StreamAcked.Registered.Children (calls.load .stream)

structure Ready (l : Load os.profile) (a : Invocation os) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  find : FindEnv a z.calls
  reset : MarkEnv a z.calls
  stream : StreamEnv a z.calls z.links

inductive History where
  | ignored (xs : List Event)
  | stale (xs : List Event) (fs : List RefStream.Registered.TraceEvent) (ys : List Event)
  | reset (xs : List Event) (fs : List RefStream.Registered.TraceEvent) (ys : List Event)
      (ms : List StreamResetAcked.Registered.TraceEvent) (tail : List Event)
  | stream (xs : List Event) (fs : List RefStream.Registered.TraceEvent) (ys : List Event)
      (log : StreamAcked.ARM64.History) (tail : List Event)

def History.count : History → Nat
  | .ignored xs => xs.length
  | .stale xs fs ys => xs.length + fs.length + ys.length
  | .reset xs fs ys ms tail => xs.length + fs.length + ys.length + ms.length + tail.length
  | .stream xs fs ys log tail => xs.length + fs.length + ys.length + log.count + tail.length

def pcOf (s : State) := StreamAcked.ARM64.pcOf s
def linkOf (s : State) := StreamAcked.ARM64.linkOf s

variable (a : Invocation os) (z : Deployment l a)

def execute (k : Option Site) (s t : State) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .find => findRaw (z.calls.load .find) s t
  | some .reset => markRaw (z.calls.load .reset) s t
  | some .stream => streamRaw a z.calls z.links s t

def place (k : Option Site) (s : State) :=
  Location (buffers a) z.calls (pcOf s) (linkOf s) k

def stepAt (s t : State) := ∃ k, place a z k s ∧ execute a z k s t

def rawReturn (t : State) :=
  StreamAcked.Registered.Path (stepAt a z) a.initial t ∧ pcOf t = some (buffers a).ret

structure Segment (es : List Event) (s t : State) : Prop where
  steps : Steps (buffers a).entry es s t
  safe : ∀ ev ∈ es, allowed os.profile (buffers a) ev

structure Lookup (s : State) (fs : List RefStream.Registered.TraceEvent) (u : State) : Prop where
  site : place a z (some .find) s
  run : FindRun (z.calls.load .find) s fs u

inductive Checked : History → State → Prop where
  | ignored {xs t} (path : Segment a xs a.initial t) : Checked (.ignored xs) t
  | stale {xs fs ys s u t} (lead : Segment a xs a.initial s)
      (call : Lookup a z s fs u) (exit : Segment a ys u t) : Checked (.stale xs fs ys) t
  | reset {xs fs ys ms tail s u w y t} (lead : Segment a xs a.initial s)
      (call : Lookup a z s fs u) (setup : Segment a ys u w)
      (site : place a z (some .reset) w) (run : MarkRun (z.calls.load .reset) w ms y)
      (exit : Segment a tail y t) : Checked (.reset xs fs ys ms tail) t
  | stream {xs fs ys log tail s u w y t} (lead : Segment a xs a.initial s)
      (call : Lookup a z s fs u) (setup : Segment a ys u w)
      (site : place a z (some .stream) w) (run : StreamRun a z.calls z.links w log y)
      (exit : Segment a tail y t) : Checked (.stream xs fs ys log tail) t

end Quic.RefAcked.ARM64
