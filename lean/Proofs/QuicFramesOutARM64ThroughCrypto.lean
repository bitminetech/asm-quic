import Proofs.QuicFramesOutARM64SendCrypto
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


abbrev CryptoLog (α : Type) := Sum MayElicit.Contract.Observations (SendLog α)

def cryptoCharge {α : Type} (p : Profile) (charge : α → Nat) : CryptoLog α → Nat :=
  gateCharge (sendCharge p charge)

def cryptoChildren (a : Invocation os) (ring : Load os.profile) (rest : Children Arm64.State) :=
  gateChildren a ring (sendChildren a rest)

noncomputable def cryptoTrace (α : Type) (a : Invocation os) (ring : Load os.profile) (q : Quic.FramesOut.State) :=
  checkCryptoLog (SendLog α) os.profile a.b ring q ++
    if emitCrypto a.b q then (sendTrace α a q).map (relabel Sum.inr) else []

theorem cryptoTraceEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation os}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) (ring : Load os.profile) :
    cryptoTrace α a ring q = cryptoTrace α other ring q' := by
  unfold cryptoTrace
  rw [sendEqual same buf calls,buf,checkCryptoEqual same,emitCryptoEq _ same]

theorem throughCrypto (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (cp : CopyImage a)
    (rc : RecordImage a) (flag : MarkImage a) {ring : Load os.profile} (gate : GateImage a ring)
    (rest : Children Arm64.State) (h : Live a s 564 q)
    (fixed : FixedGate a.b q.app.gate) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine os.profile a.b (cryptoChildren a ring rest)
      (cryptoTrace rest.Log a ring q) s t ∧ Live a t 952 (crypto (readRequest a.b (bytes a.initial.mem)) q) ∧
      ∀ charge : rest.Log → Nat,
        cost (cryptoCharge os.profile charge) (cryptoTrace rest.Log a ring q) ≤ 8614 := by
  obtain ⟨u,test,out,bound⟩ := checkCrypto e gate (sendChildren a rest) h fixed
  unfold cryptoTrace
  cases go : emitCrypto a.b q with
  | false =>
    simp only [go,Bool.false_eq_true,if_false,List.append_nil] at out ⊢
    rw [skipCrypto go]
    exact ⟨u,test,out,fun charge =>
      Nat.le_trans (bound (sendCharge os.profile charge)) (by decide)⟩
  | true =>
    simp only [go,if_true] at out ⊢
    obtain ⟨t,run,last,limit⟩ := sendCrypto e z len cp rc flag rest out.1 out.2 go sent
    have tail := run.liftCalls (d := cryptoChildren a ring rest) Sum.inr (sendOnly rest.Log a q)
      (by rintro k (rfl|rfl|rfl|rfl|rfl) s t <;> exact Iff.rfl)
      (by rintro k (rfl|rfl|rfl|rfl|rfl) s t x h <;> exact h)
    refine ⟨t,test.append tail,last,?_⟩
    intro charge
    rw [costAppend,costRelabel (cryptoCharge os.profile charge) (sendCharge os.profile charge)
      Sum.inr (fun _ => rfl)]
    exact Nat.le_trans (Nat.add_le_add (bound (sendCharge os.profile charge)) (limit charge))
      (by have := (payloadRoomOf (a := a) go).fit;omega)

end Quic.FramesOut.ARM64
