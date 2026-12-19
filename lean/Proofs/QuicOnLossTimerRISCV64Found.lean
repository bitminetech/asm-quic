import Proofs.QuicOnLossTimerRISCV64Call
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def addressOf (b : Buffers) (x : Address) := b.connection + Space.Registered.result x

structure Found (a : Invocation) (x : Address) (pc : Nat) (s t : RAMMachine) : Prop where
  ready : Ready a t pc
  keeps : Across s t
  value : HasWord t 10 (addressOf a.b x)

def ViaLookup (a : Invocation) (k : Lookup) (before after : List Event) (s t : RAMMachine) : Prop :=
  Scoped .linuxRV a.b before ∧ Scoped .linuxRV a.b after ∧
    ∃ u v, Runs a before s u ∧ engine.pc u = some (a.b.child .space) ∧
      SpaceRun a (a.calls k.index) u (pnTrace a k) v ∧
      (pnTrace a k).length ≤ 7 ∧
      Space.Registered.Footprint .linuxRV (pnKey a.b k) ∧ Runs a after v t

theorem Depart.current (d : Depart a k x s t) :
    engine.pc t = some (a.b.child .space) :=
  d.child.pc


theorem Across.regKeep {base : Address} {off dst : Nat} {v : Address}
    (h : Across s t)
    (a : Register.x18 ≠ xreg dst) (b : Register.x19 ≠ xreg dst)
    (c : Register.x20 ≠ xreg dst) (d : Register.x21 ≠ xreg dst) :
    Across s (regStep base off t dst v) := by
  unfold Across at *
  simpa only [regStep,stage,read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,
    read_put_other _ _ _ _ c,read_put_other _ _ _ _ d,
    read_put_other _ _ _ _ (by decide : Register.x18 ≠ .PC),
    read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC),
    read_put_other _ _ _ _ (by decide : Register.x19 ≠ .PC),
    read_put_other _ _ _ _ (by decide : Register.x19 ≠ .nextPC),
    read_put_other _ _ _ _ (by decide : Register.x20 ≠ .PC),
    read_put_other _ _ _ _ (by decide : Register.x20 ≠ .nextPC),
    read_put_other _ _ _ _ (by decide : Register.x21 ≠ .PC),
    read_put_other _ _ _ _ (by decide : Register.x21 ≠ .nextPC)] using h


end Quic.OnLossTimer.RISCV64
