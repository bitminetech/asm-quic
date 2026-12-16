import Expected.QuicRefLostARM64
import Proofs.QuicRefLostARM64Trail
import Proofs.QuicRefLostExpose

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : State}


def visibleSuffix (p : Buffers) (ref ptr : Address) (gone _lt : Bool) :=
  resolveTrace p ++ discardTrace p ptr ++
    (if gone then returnTrace p else retryRead p ref ++ earlierTrace p ptr ++
      (rewindTrace p ptr ++ cryptoExit p))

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
  rw [StreamLoss.Registered.Nested.unique (StreamLoss.ARM64.childEqual (lossOS os)) left right]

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

structure Completed (a : Invocation os) (z : Deployment l a) (log : History) (t : State) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (arena a t)
  trace : TraceEvidence os (publicKey os.profile a.input) log
  limit : log.count ≤ 512

end Quic.RefLost.ARM64
