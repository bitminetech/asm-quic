import Proofs.QuicFrameAckCosts
import Proofs.QuicFrameAckRISCV64Total
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 1200000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.OnAck.Registered (Batch)

abbrev Trace := List (Observation (Nested RecoveryTrace))

def charge := chargeNested (OnAck.Registered.cost Quic.OnAck.RISCV64.charge)

def budget (z : Recovery a) (x : Packet) (d : Batch) (loss : DetectLoss.Expected.Input) :=
  cost charge (plan z x []) + d.budget .linuxRV z.b loss

variable {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input}
    {delay prior count : Nat} {rs : List Range} {wire : Wire} {s : RAMMachine}

theorem planBound (z : Recovery a) {es : RecoveryTrace} (h : Concluded z x d loss es s) :
    cost charge (plan z x es) ≤ budget z x d loss := by
  unfold Concluded at h
  unfold budget plan completionLog
  cases res : x.result with
  | ack n q =>
    rw [res] at h
    have bound : OnAck.Registered.cost Quic.OnAck.RISCV64.charge es ≤ d.budget .linuxRV z.b loss := h.1.2
    exact cost_tail charge (parserLog z x) ((issueLog a.b).map Observation.step)
      [.step (callEvent a.b .recover)]
      ((successLog a.b ++ (positionLog a.b ++
        (resultLog a.b ++ restoreLog a.b))).map Observation.step)
      (recoveryEvent z es) (recoveryEvent z []) _ bound
  | _ => exact Nat.le_add_right _ _

theorem parserEqual {a' : Invocation} (z : Recovery a) (z' : Recovery a')
    (eq : a.b = a'.b) (x : Packet) (es : RecoveryTrace) :
    (plan z x es : Trace) = plan z' x es := by
  cases a
  cases a'
  simp only at eq
  subst_vars
  rfl

theorem traceEqual {a' : Invocation} (z : Recovery a) (z' : Recovery a')
    {es fs : RecoveryTrace} {t : RAMMachine} {loss' : DetectLoss.Expected.Input}
    (eq : a.b = a'.b) (buf : z.b = z'.b)
    (shared : Shared .linuxRV a.b z.b x d (bytes a a.initial) (bytes a' a'.initial) loss loss')
    (left : Concluded z x d loss es s) (right : Concluded z' x d loss' fs t) :
    (plan z x es : Trace) = plan z' x fs := by
  apply Eq.trans (parserEqual z z' eq x es)
  suffices es = fs by rw [this]
  unfold Concluded at left right
  cases outcome : x.result with
  | ack n q =>
    rw [outcome] at left right
    obtain ⟨u,one,trace⟩ := left.1.1
    obtain ⟨v,two,trace'⟩ := right.1.1
    rw [← eq,← buf] at two
    exact Quic.OnAck.RISCV64.Shown.equal (a := z.invokeAt u) (a' := z'.invokeAt v)
      (d := d) (x := loss) (x' := loss') buf one.valid
      (fun _ => shared n q outcome _ _ one two) trace trace'
  | _ =>
    rw [outcome] at left right
    exact left.1.trans right.1.symm

end Quic.FrameAck.RISCV64
