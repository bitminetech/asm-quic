import Expected.QuicOnClientHelloDecoder
import Proofs.QuicOnClientHelloPrepared

namespace Quic.OnClientHello.Registered

open Quic.Baseline
open Quic.Rd16 (TraceEvent relativeAddress)

def Before (target : Address) (log : List TraceEvent) : Prop :=
  ∀ event ∈ log, event.1 ≠ target

variable {target base : Address} {xs ys : List TraceEvent} {e : TraceEvent}

theorem before_cons : Before target (e :: xs) ↔ e.1 ≠ target ∧ Before target xs := by
  simp [Before]

theorem before_nil : Before target [] := by simp [Before]

theorem before_site (far : 44 ≤ (target-base).toNat) (i : Nat) (small : i < 44) :
    relativeAddress base i ≠ target := by
  rintro rfl
  rw [relativeAddress,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at far
  have := Nat.mod_le i (2^64)
  omega

end Quic.OnClientHello.Registered
