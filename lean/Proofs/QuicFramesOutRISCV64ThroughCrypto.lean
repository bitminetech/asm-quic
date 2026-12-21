import Proofs.QuicFramesOutRISCV64SendCrypto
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


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}


abbrev CryptoLog (α : Type) := Sum MayElicit.Contract.Observations (SendLog α)

def cryptoCharge {α : Type} (charge : α → Nat) : CryptoLog α → Nat :=
  gateCharge (sendCharge charge)

def cryptoChildren (a : Invocation) (z : PutImage a) (ring : Load .linuxRV) (rest : Children RAMMachine) :=
  gateChildren a ring (sendChildren a z rest)

noncomputable def cryptoTrace (α : Type) (a : Invocation) (ring : Load .linuxRV) (q : Quic.FramesOut.State) :=
  checkCryptoLog (SendLog α) a.b ring q ++
    if emitCrypto a.b q then (sendTrace α a q).map (relabel Sum.inr) else []

theorem cryptoTraceEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) (ring : Load .linuxRV) :
    cryptoTrace α a ring q = cryptoTrace α other ring q' := by
  unfold cryptoTrace
  rw [sendEqual same buf calls,buf,checkCryptoEqual same,emitCryptoEq _ same]

theorem throughCrypto (e : Loaded l a) (z : PutImage a) (len : LengthImage a) (cp : CopyImage a)
    (rc : RecordImage a) (flag : MarkImage a) {ring : Load .linuxRV} (gate : GateImage a ring)
    (rest : Children RAMMachine) (h : Live l a s 474 q)
    (fixed : FixedGate a.b q.app.gate) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine .linuxRV a.b (cryptoChildren a z ring rest)
      (cryptoTrace rest.Log a ring q) s t ∧ Live l a t 794 (crypto (readRequest a.b (bytes a a.initial)) q) ∧
      ∀ charge : rest.Log → Nat,
        cost (cryptoCharge charge) (cryptoTrace rest.Log a ring q) ≤ 8614 := by
  obtain ⟨u,test,out,bound⟩ := checkCrypto e gate (sendChildren a z rest) h fixed
  unfold cryptoTrace
  cases go : emitCrypto a.b q with
  | false =>
    simp only [go,Bool.false_eq_true,if_false,List.append_nil] at out ⊢
    rw [skipCrypto go]
    exact ⟨u,test,out,fun charge =>
      Nat.le_trans (bound (sendCharge charge)) (by decide)⟩
  | true =>
    simp only [go,if_true] at out ⊢
    obtain ⟨t,run,last,limit⟩ := sendCrypto e z len cp rc flag rest out.1 out.2 go sent
    have tail := run.liftCalls (d := cryptoChildren a z ring rest) Sum.inr (sendOnly rest.Log a q)
      (by rintro k (rfl|rfl|rfl|rfl|rfl) s t <;> exact Iff.rfl)
      (by rintro k (rfl|rfl|rfl|rfl|rfl) s t x h <;> exact h)
    refine ⟨t,test.append tail,last,?_⟩
    intro charge
    rw [costAppend,costRelabel (cryptoCharge charge) (sendCharge charge)
      Sum.inr (fun _ => rfl)]
    exact Nat.le_trans (Nat.add_le_add (bound (sendCharge charge)) (limit charge))
      (by have := (payloadRoomOf (a := a) go).fit;omega)

end Quic.FramesOut.RISCV64
