import Expected.QuicRefLostRISCV64
import Proofs.QuicRefLostRISCV64Trail
import Proofs.QuicRefLostExpose

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : RAMMachine}


def visibleSuffix (p : Buffers) (ref ptr : Address) (gone lt : Bool) :=
  resolveTrace p ++ discardTrace p ptr ++
    (if gone then returnTrace p else retryRead p ref ++ earlierTrace p ptr ++
      (if lt then rewindTrace p ptr ++ cryptoExit p else returnTrace p))

def Visible (k : Public) (h : History) : Prop :=
  let p := k.buffers
  let r := k.frame
  let lead := prefixTrace p r k.tag
  let lookup := RefStream.Registered.trace .linuxRV
  match k.choice with
  | .ignored => h = .ignored (openTrace p r k.tag ++ returnTrace p)
  | .retire => h = .ignored (openTrace p r k.tag ++ retireTrace p r k.conn ++ retireExit p)
  | .advertise => h = .ignored (openTrace p r k.tag ++ connFlagTrace p (k.conn+72) ++ returnTrace p)
  | .crypto key ptr gone lt => h = .crypto
      (openTrace p r k.tag ++ (spaceSetup p ++ [callEvent p .space]))
      (Space.Registered.trace .linuxRV key) (visibleSuffix p r ptr gone lt)
  | .stale key => h = .stale lead (lookup key) (selectTrace p ++ returnTrace p)
  | .flag key ptr => h = .stale lead (lookup key)
      (selectTrace p ++ liveTrace p ++ streamFlagTrace p ptr ++ flagExit p)
  | .stream key info => ∃ log, ChildTrace info log ∧
      h = .stream lead (lookup key) (retryTrace p r) log (streamExit p)

theorem Visible.unique {k : Public} {h j : History} (x : Visible k h) (y : Visible k j) :
    h = j := by
  unfold Visible at x y
  dsimp only at x y
  cases route : k.choice <;> rw [route] at x y
  all_goals first | exact x.trans y.symm | skip
  obtain ⟨l,vis,rfl⟩ := x
  obtain ⟨m,other,rfl⟩ := y
  obtain ⟨xs,left,rfl⟩ := vis
  obtain ⟨ys,right,rfl⟩ := other
  rw [StreamLoss.Registered.Nested.unique (StreamLoss.RVBody.childEqual) left right]

theorem expose (a : Invocation) :
    publicKey .linuxRV a.input =
      ⟨buffers a,frameRef a,tag a,connection a,
        disclose (route (tag a)) (answer a) (lookupKey a) (livePtr a + 48)
          (lossKey .linuxRV (buffers a) (arena a a.initial) (answer a) (packet a)) (pnKey a)
          (spacePtr a) (discarded a) (decide (retryAt a < sentWord a))⟩ := by
  rfl

/-- Keep the route match abstract when eliminating a completed run. -/
structure TraceEvidence (k : Public) (h : History) : Prop where
  visible : Visible k h

structure Completed (a : Invocation) (z : Deployment l a) (log : History) (t : RAMMachine) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (arena a t)
  trace : TraceEvidence (publicKey .linuxRV a.input) log
  limit : log.count ≤ 512

end Quic.RefLost.RISCV64
