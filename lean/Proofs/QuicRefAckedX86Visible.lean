import Expected.QuicRefAckedX86
import Proofs.QuicRefAckedX86Det
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : Cpu}


def Visible (os : OS) (k : Public) (h : History) : Prop :=
  let p := k.buffers
  let r := k.frame
  let lead := prefixTrace p r k.tag
  let lookup := RefStream.Registered.trace os.profile
  match k.route with
  | .ignored => h = .ignored (openTrace p r k.tag ++ returnTrace p)
  | .stale key => h = .stale lead (lookup key) (selectTrace p ++ returnTrace p)
  | .reset key mark => h = .reset lead (lookup key) (resetTrace p r)
      (StreamResetAcked.Registered.trace os.profile mark) (returnTrace p)
  | .stream key info => ∃ log, StreamAcked.X86_64.Visible os info log ∧
      h = .stream lead (lookup key) (streamTrace p r) log (backTrace p ++ returnTrace p)

theorem Visible.unique {k : Public} {h j : History} (x : Visible os k h) (y : Visible os k j) :
    h = j := by
  unfold Visible at x y
  dsimp only at x y
  cases route : k.route <;> rw [route] at x y
  all_goals first | exact x.trans y.symm | skip
  obtain ⟨l,vis,rfl⟩ := x
  obtain ⟨m,other,rfl⟩ := y
  rw [vis.unique other]

theorem expose (a : Invocation os) :
    publicKey os.profile a.input =
      ⟨buffers a,frameRef a,tag a,
        if tag a = 2 ∨ tag a = 7 then
          if answer a = 0 then .stale (lookupKey a)
          else if tag a = 7 then .reset (lookupKey a) (markKey a)
          else .stream (lookupKey a) (streamKey a.input (streamLayout os.profile (buffers a)) (packet a))
        else .ignored⟩ := by
  cases os <;> rfl

theorem stream_layout (e : Loaded l a) (d : Children l) :
    streamBuffers d (buffers a) = streamLayout os.profile (buffers a) := by
  unfold streamBuffers streamLayout
  rw [(bound_calls e d).dest,(bound_calls e d).ret]

/-- Keep the route match abstract when eliminating a completed run. -/
structure TraceEvidence (os : OS) (k : Public) (h : History) : Prop where
  visible : Visible os k h

structure Completed (a : Invocation os) (z : Deployment l a) (log : History) (t : Cpu) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (arena a t)
  trace : TraceEvidence os (publicKey os.profile a.input) log
  limit : log.count ≤ 2176 + 2448 * a.input.offsets.length

theorem Ready.targets (h : Ready l a z) : Targets (buffers a) := by
  have b := bound_calls h.loaded z.calls
  have start (r : Region) (pos : 0 < r.size) : r.Contains r.base :=
    ⟨Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
  have fit : 0 + 352 ≤ (buffers a).extent := by
    have hi : 1480 ≤ (buffers a).extent := a.input.header
    omega
  obtain ⟨eng,_,im⟩ := h.stream.installed a.initial (fun _ _ => rfl) 0 fit (by decide)
  have lookup : canonical (z.calls.load .find).actualEntry = true :=
    (h.find.executable _ (start _ (by change 0 < 63;decide))).2
  have stream : canonical (z.calls.load .stream).actualEntry = true :=
    (im.executable _ (start _ (by change 0 < (StreamAcked.Registered.image os.profile).length; cases os <;> decide +kernel))).2
  have reset : canonical (z.calls.load .reset).actualEntry = true :=
    (h.reset.executable _ (start _ (by change 0 < 7;decide))).2
  rw [destination b] at lookup stream reset
  exact ⟨lookup,stream,reset⟩

end Quic.RefAcked.X86_64
