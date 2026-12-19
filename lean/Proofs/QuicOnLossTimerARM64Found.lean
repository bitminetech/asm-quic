import Proofs.QuicOnLossTimerARM64Call
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def addressOf (b : Buffers) (x : Address) := b.connection + Space.Registered.result x

structure Found (a : Invocation os) (x : Address) (pc : Nat) (s t : State) : Prop where
  ready : Ready a t pc
  keeps : Across s t
  value : reg t 0 = addressOf a.b x

def ViaLookup (a : Invocation os) (k : Lookup) (before after : List Event) (s t : State) : Prop :=
  Scoped os.profile a.b before ∧ Scoped os.profile a.b after ∧
    ∃ u v, Runs a before s u ∧ engine.pc u = some (a.b.child .space) ∧
      SpaceRun (a.calls k.index) u (pnTrace a k) v ∧
      (pnTrace a k).length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a.b k os.profile) ∧ Runs a after v t

theorem Depart.current (d : Depart a k x s t) :
    engine.pc t = some (a.b.child .space) :=
  congrArg some d.child.pc


end Quic.OnLossTimer.ARM64
