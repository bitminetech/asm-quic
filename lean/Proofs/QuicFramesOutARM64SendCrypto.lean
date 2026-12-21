import Proofs.QuicFramesOutARM64CommitCrypto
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


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}


abbrev SendLog (α : Type) :=
  Sum PutLog (Sum Quic.Put24.Contract.Public (Sum CopyLog (Sum RecordLog (Sum MarkLog α))))

def sendCharge {α : Type} (p : Profile) (charge : α → Nat) : SendLog α → Nat :=
  varintCharge (lengthCharge p (copyCharge (recordCharge (markCharge charge))))

def sendChildren (a : Invocation os) (rest : Children Arm64.State) :=
  varintChildren a (lengthChildren a (copyChildren a (recordChildren a (markChildren a rest))))

def commitLabel {α : Type} (x : Sum RecordLog (Sum MarkLog α)) : SendLog α :=
  .inr (.inr (.inr x))

noncomputable def sendTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :=
  writeCryptoTrace (Sum RecordLog (Sum MarkLog α)) a q ++
    (commitTrace α a q).map (relabel commitLabel)

theorem sendEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation os}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) :
    sendTrace α a q = sendTrace α other q' := by
  unfold sendTrace
  rw [writeCryptoEqual same buf calls,commitEqual same buf calls]

def sending (k : Callee) := k = .varint ∨ k = .length ∨ k = .copy ∨ k = .record ∨ k = .mark

theorem sendOnly (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :
    OnlyCalls sending (sendTrace α a q) := by
  unfold sendTrace writeCryptoTrace headerTrace offsetTrace lengthTrace
  refine OnlyCalls.append (OnlyCalls.append (OnlyCalls.append (OnlyCalls.append
    (OnlyCalls.append (OnlyCalls.append (OnlyCalls.steps _ _) ?_) (OnlyCalls.steps _ _))
    (OnlyCalls.reindex (OnlyCalls.append (OnlyCalls.steps _ _)
      (OnlyCalls.append (OnlyCalls.steps _ _) ?_)) _)) (OnlyCalls.steps _ _))
    (OnlyCalls.reindex ?_ _)) (OnlyCalls.reindex ?_ _)
  · intro k x hit
    simp [fieldLog] at hit
    exact .inl hit.1
  · intro k x hit
    simp at hit
    exact .inr (.inl hit.1)
  · intro k x hit
    exact .inr (.inr (.inl (payloadOnly _ a q k x hit)))
  · intro k x hit
    exact .inr (.inr (.inr (commitOnly _ a q k x hit)))

theorem sendCrypto (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (cp : CopyImage a)
    (rc : RecordImage a) (flag : MarkImage a) (rest : Children Arm64.State)
    (start : Live a s 632 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine os.profile a.b (sendChildren a rest)
      (sendTrace rest.Log a q) s t ∧ Live a t 952 (crypto (readRequest a.b (bytes a.initial.mem)) q) ∧
      ∀ charge : rest.Log → Nat,
        cost (sendCharge os.profile charge) (sendTrace rest.Log a q) ≤ 258 + 7 * sendCount a.b q := by
  obtain ⟨u,write,h,bound⟩ := writeCrypto e z len cp (recordChildren a (markChildren a rest))
    start budget go sent
  obtain ⟨t,commit,last⟩ := commitCrypto e rc flag rest h go sent
  have tail := commit.liftCalls (d := sendChildren a rest) commitLabel (commitOnly rest.Log a q)
    (by rintro k (rfl|rfl) s t <;> exact Iff.rfl)
    (by rintro k (rfl|rfl) s t x h <;> exact h)
  refine ⟨t,write.append tail,last,?_⟩
  intro charge
  rw [sendTrace,costAppend,costRelabel (sendCharge os.profile charge) (recordCharge (markCharge charge))
    commitLabel (fun _ => rfl)]
  unfold sendCharge
  have left := bound (recordCharge (markCharge charge))
  have right := commitCost charge a q
  exact Nat.le_trans (Nat.add_le_add left right) (by omega)

end Quic.FramesOut.ARM64
