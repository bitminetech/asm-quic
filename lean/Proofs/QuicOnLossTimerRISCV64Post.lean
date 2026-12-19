import Proofs.QuicOnLossTimerRISCV64KeyPick
import Proofs.QuicOnLossTimerPost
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

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {m : Bytes} {v w : Address}

theorem Saved.stateStore (h : Saved a m) (e : Loaded load a) (area : inside a.b.arena v 8)
    (value : Address) : Saved a (written m v value) := by
  apply Spill.keep h
  intro i hi
  exact wordPreserved _ _ _ _ (e.geometry.keep_stack area (save_cell e i hi).read)

structure Updated (a : Invocation) (s : RAMMachine) (pc : Nat) (m : Bytes) : Prop
    extends Base a s pc where
  view : View a.b (bytes a s) m
  state : HasWord s 22 (a.b.state)
  conn : HasWord s 9 (a.b.connection)

structure Pending (a : Invocation) (q : Space) (pc : Nat) (m : Bytes) (s : RAMMachine) : Prop where
  current : Updated a s pc m
  index : HasWord s 20 (q.id)
  saved : HasWord s 21 (spaceBase a.b.connection q)

end Quic.OnLossTimer.RISCV64
