import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64RingTrace

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

open Quic.RingTidy.RISCV64 (Call Fetched observe prefixEvents suffixEvents executePrefix executeScan executeSuffix)

theorem ringPC (h : Grants g) {pc : Address} (small : (pc-(g.base-48)).toNat < 42) :
    pc ≠ g.resume ∧ handler g pc =
      if (pc-(g.base-48)).toNat < 6 then executePrefix else
      if (pc-(g.base-48)).toNat < 34 then executeScan else executeSuffix := by
  refine ⟨fun eq => by rw [eq] at small;exact Nat.not_lt.mpr h.away.2.2.2 small,?_⟩
  have apart : 246 ≤ (pc-g.base).toNat := by bv_omega
  have other : 42 ≤ (pc-(g.base-672)).toNat := by bv_omega
  have third : 20 ≤ (pc-(g.base-2544)).toNat := by bv_omega
  simp only [handler,if_neg (show ¬(pc-g.base).toNat < 28 by omega),
    if_neg (show ¬(pc-g.base).toNat < 216 by omega),if_neg (Nat.not_lt.mpr apart),
    if_neg (Nat.not_lt.mpr other),if_neg (Nat.not_lt.mpr third)]

theorem ringPath (h : Grants g) {exec : instruction → SailM ExecutionResult} {es : List REvent}
    (run : Fetched (g.base-48) exec es m t) {lo hi : Nat} (bound : hi ≤ 42)
    (fits : ∀ e ∈ es, rangeOK (g.base-48) lo hi e)
    (which : ∀ i, lo ≤ i → i < hi →
      (if i < 6 then executePrefix else if i < 34 then executeScan else executeSuffix) = exec) :
    Until g m t := by
  induction run with
  | done => exact .done _
  | @next e tail s u after obs step rest ih =>
    have pc : s.regs.get? .PC = some e.1 := by
      unfold observe at obs
      cases ip : s.regs.get? .PC with
      | none => simp [ip] at obs
      | some p =>
        rw [ip] at obs
        have eq := Option.some.inj obs
        exact congrArg some (congrArg Prod.fst eq)
    obtain ⟨low,high⟩ := fits e (by simp)
    obtain ⟨active,whereAt⟩ := ringPC h (pc := e.1) (Nat.lt_of_lt_of_le high bound)
    exact (childStep active (whereAt.trans (which _ low high)) pc step).trans
      (ih (fun _ he => fits _ (List.mem_cons_of_mem _ he)))

theorem ringRoute (h : Grants g) (c : Call) (entry : c.base = g.base-48)
    {s u : RAMMachine}
    (pre : Fetched c.base executePrefix (prefixEvents c) c.entry c.prefix)
    (scan : Fetched c.base executeScan c.scanEvents c.prefix u)
    (post : Fetched c.base executeSuffix (suffixEvents c) u s) : Until g c.entry s := by
  rw [entry] at pre scan post
  have a := ringPath h pre (lo := 0) (hi := 6) (by decide) (by
    rw [← entry]
    simp only [prefixEvents,List.forall_mem_cons,List.not_mem_nil,forall_const,and_true]
    repeat' first | exact inRange (by decide) (by decide) (by decide) | apply And.intro | simp)
    (fun _ _ hi => if_pos hi)
  have b := ringPath h scan (lo := 6) (hi := 34) (by decide) (by rw [← entry];exact scanRange _ _ _ _ _ _)
    (fun _ lo hi => by rw [if_neg (Nat.not_lt.mpr lo),if_pos hi])
  have d := ringPath h post (lo := 34) (hi := 42) (by decide) (by
    rw [← entry]
    simp only [suffixEvents,List.forall_mem_cons,List.not_mem_nil,forall_const,and_true]
    repeat' first | exact inRange (by decide) (by decide) (by decide) | apply And.intro | simp)
    (fun i lo _ => by rw [if_neg (by omega : ¬ i < 6),if_neg (Nat.not_lt.mpr lo)])
  exact a.trans (b.trans d)

end Quic.DropSpaceRecords.RISCV64
