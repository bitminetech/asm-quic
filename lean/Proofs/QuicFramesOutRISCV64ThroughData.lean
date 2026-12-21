import Proofs.QuicFramesOutRISCV64DataLift

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}


variable {ring : Load .linuxRV}

abbrev DataLog (α : Type) := CryptoLog (Sum AppLog α)

def dataCharge {α : Type} (charge : α → Nat) : DataLog α → Nat :=
  cryptoCharge (appCharge (AppFrames.Registered.charge .linuxRV) charge)

def dataChildren (a : Invocation) (z : PutImage a) (ring : Load .linuxRV) (d : AppMap .linuxRV)
    (rest : Children RAMMachine) :=
  cryptoChildren a z ring (appChildren a d rest)

def beforePing (a : Invocation) :=
  application (readRequest a.b (bytes a a.initial)) (beforeApp a.b (bytes a a.initial))

noncomputable def dataTrace (α : Type) (a : Invocation) (ring : Load .linuxRV) (es : AppLog) :
    List (Observation (DataLog α)) :=
  cryptoTrace (Sum AppLog α) a ring (afterAck a.b (bytes a a.initial)) ++
    ((appTrace α a es).map (relabel dataLabel) ++
     (pingTrace (Sum AppLog α) a ring (beforePing a)).map (relabel pingLabel))

theorem ordinaryResult (phase : a.b.phase ≠ 3) :
    result a = ping (readRequest a.b (bytes a a.initial)) (beforePing a) := by
  unfold result answer outcome reference
  rw [if_neg (show (request a.b _ _).phase ≠ 3 from phase)]
  rfl

theorem throughData (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (cp : CopyImage a)
    (rc : RecordImage a) (flag : MarkImage a) (gate : GateImage a ring) (app : AppImage a d)
    (rest : Children RAMMachine) (h : Live l a s 474 (afterAck a.b (bytes a a.initial)))
    (phase : a.b.phase ≠ 3) :
    ∃ es t, Route engine .linuxRV a.b (dataChildren a z ring d rest)
      (dataTrace rest.Log a ring es) s t ∧ AppSeen a d (beforeApp a.b (bytes a a.initial)) es ∧
      Live l a t 970 (result a) ∧
      ∀ charge : rest.Log → Nat,
        cost (dataCharge charge) (dataTrace rest.Log a ring es) ≤
          10000 + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  have fixed := FixedGate.after a.b (bytes a a.initial)
  obtain ⟨u,cr,next,costCr⟩ := throughCrypto e z len cp rc flag gate (appChildren a d rest)
    h fixed (afterAckSent _ _)
  obtain ⟨es,v,applied,seen,live,stable⟩ := throughApp e app rest next
    (fixed.cryptoStep _) (beforeAppUnvisited _ _)
  obtain ⟨t,pingRun,last,costPing⟩ := throughPing e flag gate (appChildren a d rest) live stable
  rw [ordinaryResult phase]
  refine ⟨es,t,cr.append ((liftApp z ring rest applied).append
    (liftPing z (appChildren a d rest) pingRun)),seen,last,?_⟩
  intro charge
  let inner : Sum AppLog rest.Log → Nat := appCharge (AppFrames.Registered.charge .linuxRV) charge
  rw [dataTrace,costAppend,costAppend,
    costRelabel (dataCharge charge) inner dataLabel (fun _ => rfl),
    costRelabel (dataCharge charge) (gateCharge (markCharge inner)) pingLabel
      (by intro x;cases x <;> rfl)]
  exact Nat.le_trans (Nat.add_le_add (costCr inner) (Nat.add_le_add (seen.bound charge)
    (costPing inner))) (by omega)

end Quic.FramesOut.RISCV64
