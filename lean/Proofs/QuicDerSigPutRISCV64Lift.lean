import Proofs.QuicDerSigPutRISCV64Execution

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.DerIntPut (Access)
open Quic.DerIntPut.RISCV64 (scalar observed)

private def perform (width : Nat) (ins : instruction) : SailM (Option Access) := do
  let access ← observed ins
  if ← retireDecoded scalar width ins then return some access else return none

private theorem illegalStep (width : Nat) (ins : instruction) (s t : RAMMachine) (e : Access)
    (illegal : scalar ins = pure (.Illegal_Instruction ())) :
    (perform width ins).run s ≠ .ok (some e) t := by
  intro h
  unfold perform at h
  rw [run_bind] at h
  cases hs : (observed ins).run s with
  | error => simp [hs] at h
  | ok acc state =>
    simp only [hs] at h
    unfold retireDecoded at h
    rw [run_bind, run_bind] at h
    cases readPC : (get_arch_pc ()).run state with
    | error => simp [readPC] at h
    | ok pc s' =>
      simp only [readPC, run_bind, run_next_pc, illegal, run_pure, Bool.false_eq_true, if_false] at h
      cases h

private theorem liftExpanded (width : Nat) (ins : instruction) (s t : RAMMachine) (e : Access)
    (h : (perform width (Quic.DerIntPut.RISCV64.expand ins)).run s = .ok (some e) t) :
    (perform width (expand ins)).run s = .ok (some e) t := by
  cases ins <;> first | exact h | exact (illegalStep width _ s t e rfl h).elim

theorem liftFetchedStep {s t : RAMMachine} {e : Access}
    (h : Quic.DerIntPut.RISCV64.fetchedStep.run s = .ok (some e) t) :
    fetchedStep.run s = .ok (some e) t := by
  change (Quic.DerIntPut.RISCV64.fetchDecode >>= fun d =>
    match d with | some (w, i) => perform w i | none => pure none).run s = _ at h
  change (fetchDecode >>= fun d =>
    match d with | some (w, i) => perform w i | none => pure none).run s = _
  unfold fetchDecode Quic.DerIntPut.RISCV64.fetchDecode at *
  simp only [bind_assoc, run_bind (fetch ())] at *
  revert h
  cases (fetch ()).run s with
  | error => intro h; cases h
  | ok result state =>
    cases result with
    | F_RVC word =>
      simp only [run_bind, run_pure]
      cases (encdec_compressed_backwards word).run state with
      | error => intro h; cases h
      | ok inst after => exact liftExpanded 2 inst after t e
    | F_Base word =>
      simp only [run_bind, run_pure]
      cases (encdec_backwards word).run state with
      | error => intro h; cases h
      | ok inst after => exact liftExpanded 4 inst after t e
    | _ => simp only [run_bind, run_pure]; exact id

theorem liftInteger {s t : RAMMachine} {events : List Access}
    (run : Quic.DerIntPut.RISCV64.Executes events s t) : Executes events s t := by
  induction run with
  | stop => exact .stop _
  | next pc step _ ih => exact .next pc (liftFetchedStep step) ih

end Quic.DerSigPut.RISCV64
