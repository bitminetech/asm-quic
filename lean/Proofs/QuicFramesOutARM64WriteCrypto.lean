import Proofs.QuicFramesOutReindex
import Proofs.QuicFramesOutARM64ThroughPayload
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}


def copyLabel {α : Type} (x : Sum CopyLog α) :
    Sum PutLog (Sum Quic.Put24.Contract.Public (Sum CopyLog α)) :=
  .inr (.inr x)

noncomputable def writeCryptoTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :=
  headerTrace (Sum CopyLog α) a q ++ (payloadTrace α a q).map (relabel copyLabel)

theorem writeCryptoEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation os}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) :
    writeCryptoTrace α a q = writeCryptoTrace α other q' := by
  unfold writeCryptoTrace
  rw [headerTraceEqual same buf calls,payloadTraceEqual same buf calls]

theorem writeCrypto (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (cp : CopyImage a)
    (rest : Children Arm64.State) (start : Live a s 632 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine os.profile a.b (varintChildren a (lengthChildren a (copyChildren a rest)))
      (writeCryptoTrace rest.Log a q) s t ∧ PayloadDone a t q ∧
      ∀ charge : rest.Log → Nat, cost (varintCharge (α := PutLog) (lengthCharge os.profile (copyCharge charge))) (writeCryptoTrace rest.Log a q) ≤
        214 + 7 * sendCount a.b q := by
  obtain ⟨u,head,h⟩ := throughHeader e z len (copyChildren a rest) start budget go sent
  obtain ⟨t,run,done,bound⟩ := throughPayload e cp rest h go
  have tail := run.liftCalls (d := varintChildren a (lengthChildren a (copyChildren a rest))) copyLabel (payloadOnly rest.Log a q)
    (by rintro k rfl s t;exact Iff.rfl) (by rintro k rfl s t x h;exact h)
  refine ⟨t,head.append tail,done,?_⟩
  intro charge
  rw [writeCryptoTrace,costAppend,costRelabel _ (copyCharge charge) copyLabel (fun _ => rfl)]
  have := headerCost (copyCharge charge) a q
  have := bound charge
  omega

end Quic.FramesOut.ARM64
