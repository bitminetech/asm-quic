import Proofs.QuicActionRISCV64Success

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem traceFetch {k : Registered.Public} (h : Geometry .linuxRV image k) :
    ∀ e ∈ traceAt k, Fits (k.code image) ⟨.fetch, e.pc, e.width⟩ := by
  have fitsAt (i w : Nat) (pos : 0 < w) (bound : i+w ≤ 68) :
      Fits (k.code image) ⟨.fetch,address k.entry i,w⟩ := fitsAddress h.codeValid pos bound
  have body (n : Nat) (p : Address) :
      ∀ e ∈ loopTrace k.entry p n, Fits (k.code image) ⟨.fetch,e.pc,e.width⟩ := by
    induction n generalizing p with
    | zero => simp [loopTrace]
    | succ n ih =>
      intro e he
      simp only [loopTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with (rfl | rfl | rfl | rfl) | tail
      all_goals first | exact ih _ _ tail | simp only [writeAt,ordinary]; apply fitsAt <;> decide
  intro e he
  by_cases fit : k.fits
  · simp only [traceAt,if_pos fit,beginTrace,headTrace,tailTrace,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at he
    rcases he with (rfl|rfl|rfl|rfl|rfl|rfl) |
      ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | rest) | (rfl|rfl|rfl|rfl)
    all_goals first | exact body _ _ _ rest | simp only [readAt,writeAt,ordinary]; apply fitsAt <;> decide
  · simp only [traceAt,if_neg fit,beginTrace,shortTrace,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at he
    rcases he with (rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl)
    all_goals simp only [readAt,ordinary]; apply fitsAt <;> decide

theorem replayMatches {l : Load .linuxRV} {x t : Guest}
    {trace : List InstructionEvent} {effects : List ExternalAction}
    (h : Entry l x) (run : registered.execute l x trace effects t) :
    trace = traceAt (key l x) ∧ effects = [] ∧
    registered.status t = status ((key l x).commit (kind x)) ∧
    Completed (key l x) (kind x) (view x x.machine).byteAt (registered.after t) ∧ registered.abi l x t := by
  obtain ⟨u, uRun, stat, bytes, abi⟩ := reached h
  obtain ⟨tr, m⟩ := run.1.unique uRun.1
  have same : t = u := by
    have out : {t with machine := x.machine} = {u with machine := x.machine} :=
      run.2.1.trans uRun.2.1.symm
    have eq := congrArg (fun y : Guest => {y with machine := t.machine}) out
    simp only at eq
    exact eq.trans (by rw [m]; rfl)
  subst u
  exact ⟨tr, run.2.2, stat, bytes, abi⟩

theorem linux_equal : LinuxExpected := by
  apply equalOfRunFacts
  constructor
  · exact fun _ _ h => h.geometry
  · constructor
    · intro l x h
      obtain ⟨t, run, _⟩ := reached h
      exact ⟨_, [], t, run⟩
    · intro l x trace effects t h run
      rw [(replayMatches h run).1]
      exact traceBound h.geometry
  · intro l x trace effects t h run
    exact (replayMatches h run).2.2.1
  · intro l x trace effects t h run
    exact (replayMatches h run).2.2.2.1
  · intro l l' s s' es es' effects effects' t t' il ir el er same
    obtain ⟨left, noLeft, _⟩ := replayMatches il el
    obtain ⟨right, noRight, _⟩ := replayMatches ir er
    refine ⟨?_, noLeft.trans noRight.symm⟩
    exact left.trans ((congrArg traceAt same).trans right.symm)
  · intro l x trace effects t h run
    rw [(replayMatches h run).1]
    exact ⟨traceFetch h.geometry, traceReads _, traceWrites h.geometry⟩
  · intro l x trace effects t h run
    exact run.2.2
  · intro l x trace effects t h run
    exact (replayMatches h run).2.2.2.2

#print axioms linux_equal

end Quic.Action.RISCV64
