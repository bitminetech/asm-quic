import Expected.QuicRefAckedRISCV64StreamEnv
import Expected.QuicRefAckedRISCV64FindRaw
import Expected.QuicRefAckedRISCV64MarkEnv
import Expected.QuicRefAckedRISCV64RawChild
import Expected.QuicRefAckedRISCV64Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedRISCV64Execution

noncomputable section
namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

variable {l : Load .linuxRV}



structure Deployment (l : Load .linuxRV) (a : Invocation) where
  calls : Children l
  links : StreamAcked.Registered.Children (calls.load .stream)
  find : FindEnv a calls

structure Ready (l : Load .linuxRV) (a : Invocation) (z : Deployment l a) : Prop where
  loaded : Loaded l a
  scratch : ∀ r ∈ [.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x21,.x22,.x23,.x24,.x8,.x9,.x19,.x20],
    (a.initial.regs.get? r).isSome
  reset : MarkEnv a z.calls
  stream : StreamEnv a z.calls z.links

inductive History where
  | ignored (xs : List Event)
  | stale (xs : List Event) (fs : List RefStream.Registered.TraceEvent) (ys : List Event)
  | reset (xs : List Event) (fs : List RefStream.Registered.TraceEvent) (ys : List Event)
      (ms : List StreamResetAcked.Registered.TraceEvent) (tail : List Event)
  | stream (xs : List Event) (fs : List RefStream.Registered.TraceEvent) (ys : List Event)
      (log : StreamAcked.RISCV64.History) (tail : List Event)

def History.count : History → Nat
  | .ignored xs => xs.length
  | .stale xs fs ys => xs.length + fs.length + ys.length
  | .reset xs fs ys ms tail => xs.length + fs.length + ys.length + ms.length + tail.length
  | .stream xs fs ys log tail => xs.length + fs.length + ys.length + log.count + tail.length

def pcOf (s : RAMMachine) := StreamAcked.RISCV64.pcOf s
def linkOf (s : RAMMachine) := StreamAcked.RISCV64.linkOf s

variable (a : Invocation) (z : Deployment l a)

def execute (k : Option Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .find => findRaw a (z.calls.load .find) s t
  | some .reset => markRaw s t
  | some .stream => streamRaw a z.calls z.links s t

def place (k : Option Site) (s : RAMMachine) :=
  Location (buffers a) z.calls (pcOf s) (linkOf s) k

def stepAt (s t : RAMMachine) := ∃ k, place a z k s ∧ execute a z k s t

def rawReturn (t : RAMMachine) :=
  StreamAcked.Registered.Path (stepAt a z) a.initial t ∧ pcOf t = some (buffers a).ret

structure Segment (es : List Event) (s t : RAMMachine) : Prop where
  steps : Steps (buffers a).entry es s t
  safe : ∀ ev ∈ es, allowed .linuxRV (buffers a) ev

structure Lookup (s : RAMMachine) (fs : List RefStream.Registered.TraceEvent) (u : RAMMachine) : Prop where
  site : place a z (some .find) s
  run : FindRun a (z.calls.load .find) s fs u

inductive Checked : History → RAMMachine → Prop where
  | ignored {xs t} (path : Segment a xs a.initial t) : Checked (.ignored xs) t
  | stale {xs fs ys s u t} (lead : Segment a xs a.initial s)
      (call : Lookup a z s fs u) (exit : Segment a ys u t) : Checked (.stale xs fs ys) t
  | reset {xs fs ys ms tail s u w y t} (lead : Segment a xs a.initial s)
      (call : Lookup a z s fs u) (setup : Segment a ys u w)
      (site : place a z (some .reset) w) (run : MarkRun a (z.calls.load .reset) w ms y)
      (exit : Segment a tail y t) : Checked (.reset xs fs ys ms tail) t
  | stream {xs fs ys log tail s u w y t} (lead : Segment a xs a.initial s)
      (call : Lookup a z s fs u) (setup : Segment a ys u w)
      (site : place a z (some .stream) w) (run : StreamRun a z.calls z.links w log y)
      (exit : Segment a tail y t) : Checked (.stream xs fs ys log tail) t

end Quic.RefAcked.RISCV64
