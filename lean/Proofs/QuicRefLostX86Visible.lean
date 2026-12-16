import Expected.QuicRefLostX86
import Proofs.QuicRefLostX86Trail
import Proofs.QuicRefLostExpose

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : Cpu}


def visibleSuffix (p : Buffers) (ref ptr : Address) (gone lt : Bool) :=
  resolveTrace p ++ discardTrace p ptr ++
    (if gone then returnTrace p else retryRead p ref ++ earlierTrace p ptr ++
      (if lt then rewindTrace p ptr ++ cryptoExit p else returnTrace p))

def Visible (os : OS) (k : Public) (h : History) : Prop :=
  let p := k.buffers
  let r := k.frame
  let lead := prefixTrace p r k.tag
  let lookup := RefStream.Registered.trace os.profile
  match k.choice with
  | .ignored => h = .ignored (openTrace p r k.tag ++ returnTrace p)
  | .retire => h = .ignored (openTrace p r k.tag ++ retireTrace p r k.conn ++ retireExit p)
  | .advertise => h = .ignored (openTrace p r k.tag ++ connFlagTrace p (k.conn+72) ++ returnTrace p)
  | .crypto key ptr gone lt => h = .crypto
      (openTrace p r k.tag ++ (spaceSetup p ++ [callEvent p .space]))
      (Space.Registered.trace os.profile key) (visibleSuffix p r ptr gone lt)
  | .stale key => h = .stale lead (lookup key) (selectTrace p ++ returnTrace p)
  | .flag key ptr => h = .stale lead (lookup key)
      (selectTrace p ++ liveTrace p ++ streamFlagTrace p ptr ++ flagExit p)
  | .stream key info => ∃ log, ChildTrace os info log ∧
      h = .stream lead (lookup key) (retryTrace p r) log (streamExit p)

theorem Visible.unique {k : Public} {h j : History} (x : Visible os k h) (y : Visible os k j) :
    h = j := by
  unfold Visible at x y
  dsimp only at x y
  cases route : k.choice <;> rw [route] at x y
  all_goals first | exact x.trans y.symm | skip
  obtain ⟨l,vis,rfl⟩ := x
  obtain ⟨m,other,rfl⟩ := y
  obtain ⟨xs,left,rfl⟩ := vis
  obtain ⟨ys,right,rfl⟩ := other
  rw [StreamLoss.Registered.Nested.unique (StreamLoss.X86_64.childEqual (lossOS os)) left right]

theorem expose (a : Invocation os) :
    publicKey os.profile a.input =
      ⟨buffers a,frameRef a,tag a,connection a,
        disclose (route (tag a)) (answer a) (lookupKey a) (livePtr a + 48)
          (lossKey os.profile (buffers a) (arena a a.initial) (answer a) (packet a)) (pnKey a)
          (spacePtr a) (discarded a) (decide (retryAt a < sentWord a))⟩ := by
  cases os <;> rfl

/-- Keep the route match abstract when eliminating a completed run. -/
structure TraceEvidence (os : OS) (k : Public) (h : History) : Prop where
  visible : Visible os k h

structure Completed (a : Invocation os) (z : Deployment l a) (log : History) (t : Cpu) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (arena a t)
  trace : TraceEvidence os (publicKey os.profile a.input) log
  limit : log.count ≤ 512

theorem Ready.targets (h : Ready l a z) : Targets (buffers a) := by
  have b := bound_calls h.loaded z.calls
  have start (r : Region) (pos : 0 < r.size) : r.Contains r.base :=
    ⟨Nat.le_refl _,Nat.lt_add_of_pos_right pos⟩
  have lookup : canonical (z.calls.load .find).actualEntry = true :=
    (h.find.executable _ (start _ (by change 0 < 63;decide))).2
  have stream : canonical (z.calls.load .stream).actualEntry = true :=
    (z.stream.executable (streamText z.calls) (by simp) _
      (start _ (by change 0 < (StreamLost.Linked.text os.profile).length
                   cases os <;> decide +kernel))).2
  have space : canonical (z.calls.load .space).actualEntry = true :=
    (h.space.executable _ (start _ (by change 0 < 22;decide))).2
  rw [destination b] at lookup stream space
  exact ⟨space,lookup,stream⟩

end Quic.RefLost.X86_64
