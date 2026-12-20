import Proofs.QuicStreamOutLift
import Proofs.QuicStreamOutRISCV64OneControl

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}

noncomputable def controlsLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (q : Quic.StreamOut.State) : List (Observation (ControlLog α)) :=
  let reset := control b.q q .reset
  let stop := control b.q reset .stop
  controlLog α b calls ring .reset q ++
    (controlLog α b calls ring .stop reset ++ controlLog α b calls ring .credit stop)

theorem controlPublic (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (k : Control) {q v : Quic.StreamOut.State} (same : ControlPublic q v) :
    controlLog α b calls ring k q = controlLog α b calls ring k v := by
  simp only [controlLog,Quic.StreamOut.State.room,same.flags,same.length,same.gate]

theorem controlsPublic (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) {q v : Quic.StreamOut.State} (same : ControlPublic q v) :
    controlsLog α b calls ring q = controlsLog α b calls ring v := by
  have reset := same.next b.q .reset
  have stop := reset.next b.q .stop
  simp only [controlsLog]
  rw [controlPublic _ _ _ _ _ same,controlPublic _ _ _ _ _ reset,
    controlPublic _ _ _ _ _ stop]

theorem runControls (e : Loaded l a) (z : GateImage a ring) (put : PutImage a)
    (recImage : RecordImage a) (mark : MarkImage a) (rest : Children RAMMachine)
    (h : Scheduled l a s (guardEntry .reset) q) :
    let log := controlsLog rest.Log a.b a.calls ring q
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest) log s t ∧
      Scheduled l a t (guardExit .credit .skip) (controls a.b.q q) ∧
      ∀ charge, cost (controlCharge charge) log ≤ 1395 := by
  intro log
  obtain ⟨v,reset,first,cr⟩ := oneControl e z put recImage mark rest .reset h
  obtain ⟨w,stop,next,cs⟩ := oneControl e z put recImage mark rest .stop first
  obtain ⟨t,credit,last,cc⟩ := oneControl e z put recImage mark rest .credit next
  refine ⟨t,.append reset (.append stop credit),last,?_⟩
  intro charge
  unfold log controlsLog
  dsimp only
  rw [costAppend,costAppend]
  exact Nat.add_le_add (cr charge) (Nat.add_le_add (cs charge) (cc charge))

end Quic.StreamOut.RISCV64
