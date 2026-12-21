import Proofs.QuicFramesOutReindex
import Proofs.QuicFramesOutRISCV64ThroughPayload
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}


def copyLabel {α : Type} (x : Sum CopyLog α) :
    Sum PutLog (Sum Quic.Put24.Contract.Public (Sum CopyLog α)) :=
  .inr (.inr x)

noncomputable def writeCryptoTrace (α : Type) (a : Invocation) (q : Quic.FramesOut.State) :=
  headerTrace (Sum CopyLog α) a q ++ (payloadTrace α a q).map (relabel copyLabel)

theorem writeCryptoEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) :
    writeCryptoTrace α a q = writeCryptoTrace α other q' := by
  unfold writeCryptoTrace
  rw [headerTraceEqual same buf calls,payloadTraceEqual same buf calls]

theorem writeCrypto (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (cp : CopyImage a)
    (rest : Children RAMMachine) (start : Live l a s 522 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine .linuxRV a.b (varintChildren a z (lengthChildren a (copyChildren a rest)))
      (writeCryptoTrace rest.Log a q) s t ∧ PayloadDone l a t q ∧
      ∀ charge : rest.Log → Nat, cost (varintCharge (α := PutLog) (lengthCharge .linuxRV (copyCharge charge))) (writeCryptoTrace rest.Log a q) ≤
        214 + 7 * sendCount a.b q := by
  obtain ⟨u,head,h⟩ := throughHeader e z len (copyChildren a rest) start budget go sent
  obtain ⟨t,run,done,bound⟩ := throughPayload e cp rest h go
  have tail := run.liftCalls (d := varintChildren a z (lengthChildren a (copyChildren a rest))) copyLabel (payloadOnly rest.Log a q)
    (by rintro k rfl s t;exact Iff.rfl) (by rintro k rfl s t x h;exact h)
  refine ⟨t,head.append tail,done,?_⟩
  intro charge
  rw [writeCryptoTrace,costAppend,costRelabel _ (copyCharge charge) copyLabel (fun _ => rfl)]
  have := headerCost (copyCharge charge) a q
  have := bound charge
  omega

end Quic.FramesOut.RISCV64
