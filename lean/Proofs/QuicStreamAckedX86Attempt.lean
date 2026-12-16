import Expected.QuicStreamAckedX86Route
import Proofs.QuicStreamAckedX86Replace
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}


def publicLayout (os : OS) (p : Buffers) (q : Request) (b : Bool) :
    RangesAdd.Registered.Layout :=
  ⟨p.listPtr q.stream,p.arg os.profile,p.childSP os.profile,
    childEntry p (addSite b),linkPC p (addSite b)⟩

private def publicInsert (es : List Quic.CrxTouches.Registered.Obs) : List Part :=
  if es.length ≤ 256 then es.map Part.range else []

theorem publicInsert_bound (es : List Quic.CrxTouches.Registered.Obs) :
    (publicInsert es).length ≤ 256 := by
  unfold publicInsert
  split <;> simp_all

noncomputable def attemptLog (os : OS) (p : Buffers) (q : Request) (b : Bool)
    (xs : List Interval) : List Part :=
  localLog [callEvent p (addSite b)] ++
    publicInsert (Classical.epsilon (InsertTrace (insertModel os) (publicLayout os p q b) q.incoming xs))

theorem attempt_run (e : Loaded l a) (targets : Targets (buffers a)) (env : InsertEnv a d)
    (b : Bool) (h : AddArgs a s (callOffset (addSite b)) r)
    (view : View (buffers a) (arena a s) m)
    (eq : pending (input a).stream m = xs)
    (wf : wellFormed xs) (size : xs.length ≤ 6) :
    ∃ t, Route a d (attemptLog os (buffers a) (input a) b xs) s t ∧
      Inserted a b t r (plan xs ⟨(input a).incoming,6⟩).1.toBitVec ∧
      View (buffers a) (arena a t) (add m (input a).stream (input a).incoming) := by
  obtain ⟨step,launching,unchanged⟩ := launch_insert e targets b h
  have prep := launching.prepared e (unchanged.trans view) eq wf size
  obtain ⟨es,t,run,log,back,out⟩ := launching.perform e env prep
  have layout : addLayout (buffers a) (input a).stream (d.load (addSite b)) =
      publicLayout os (buffers a) (input a) b := by
    unfold addLayout publicLayout
    rw [destination (bound_calls e d),continuation_eq (bound_calls e d)]
  rw [layout] at log
  have same := InsertTrace.unique (insertEqual os) log
    (Classical.epsilon_spec (p := InsertTrace (insertModel os)
      (publicLayout os (buffers a) (input a) b) (input a).incoming xs) ⟨es,log⟩)
  refine ⟨t,?_,back,out⟩
  unfold attemptLog
  rw [← same,publicInsert,if_pos (show es.length ≤ 256 from run.bound)]
  refine Route.append (.straight step ?_) (.child b run)
  intro ev mem
  rw [List.mem_singleton] at mem
  subst ev
  exact callSafe e.geometry _

end Quic.StreamAcked.X86_64
