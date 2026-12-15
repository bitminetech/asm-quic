import Proofs.QuicActionARM64Call

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false

theorem loopLength (base pointer : Address) (n : Nat) :
    (loopTrace base pointer n).length = 4*n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih => simp [loopTrace, ih]; omega

theorem loopReads (base pointer : Address) (n : Nat) : reads (loopTrace base pointer n) = [] := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih => exact ih (address pointer 8)

theorem loopWrites (base pointer : Address) (n : Nat) :
    writes (loopTrace base pointer n) = (List.range n).map (fun j => (address pointer (8*j), 8)) := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.range_succ_eq_map]
    change (pointer, 8) :: writes (loopTrace base (address pointer 8) n) =
      (List.range n |>.map Nat.succ |> List.cons 0).map _
    rw [ih, List.map_cons, List.map_map, address0]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, address_assoc, Nat.mul_succ, Nat.add_comm]

theorem loopSites (base pointer : Address) (n : Nat) :
    ∀ e ∈ loopTrace base pointer n, ∃ i < 25, e.pc = site base i ∧ e.width = 4 := by
  induction n generalizing pointer with
  | zero => simp [loopTrace]
  | succ n ih =>
    intro e member
    simp only [loopTrace, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with (rfl | rfl | rfl | rfl) | rest
    · exact ⟨15, by decide, rfl, rfl⟩
    · exact ⟨16, by decide, rfl, rfl⟩
    · exact ⟨17, by decide, rfl, rfl⟩
    · exact ⟨18, by decide, rfl, rfl⟩
    · exact ih _ e rest

theorem traceSite (k : Registered.Public) :
    ∀ e ∈ traceAt k, ∃ i < 25, e.pc = site k.entry i ∧ e.width = 4 := by
  intro e member
  by_cases fit : k.fits
  · simp only [traceAt, if_pos fit, beginTrace, headTrace, tailTrace, List.mem_append,
      List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | body) | (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl⟩
    · exact ⟨2, by decide, rfl, rfl⟩
    · exact ⟨3, by decide, rfl, rfl⟩
    · exact ⟨4, by decide, rfl, rfl⟩
    · exact ⟨5, by decide, rfl, rfl⟩
    · exact ⟨6, by decide, rfl, rfl⟩
    · exact ⟨7, by decide, rfl, rfl⟩
    · exact ⟨8, by decide, rfl, rfl⟩
    · exact ⟨9, by decide, rfl, rfl⟩
    · exact ⟨10, by decide, rfl, rfl⟩
    · exact ⟨11, by decide, rfl, rfl⟩
    · exact ⟨12, by decide, rfl, rfl⟩
    · exact ⟨13, by decide, rfl, rfl⟩
    · exact ⟨14, by decide, rfl, rfl⟩
    · exact loopSites _ _ _ _ body
    · exact ⟨19, by decide, rfl, rfl⟩
    · exact ⟨20, by decide, rfl, rfl⟩
    · exact ⟨21, by decide, rfl, rfl⟩
    · exact ⟨22, by decide, rfl, rfl⟩
  · simp only [traceAt, if_neg fit, beginTrace, shortTrace, List.mem_append,
      List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
    · exact ⟨0, by decide, rfl, rfl⟩
    · exact ⟨1, by decide, rfl, rfl⟩
    · exact ⟨2, by decide, rfl, rfl⟩
    · exact ⟨3, by decide, rfl, rfl⟩
    · exact ⟨4, by decide, rfl, rfl⟩
    · exact ⟨5, by decide, rfl, rfl⟩
    · exact ⟨6, by decide, rfl, rfl⟩
    · exact ⟨23, by decide, rfl, rfl⟩
    · exact ⟨24, by decide, rfl, rfl⟩

theorem traceFetch {p : Profile} {k : Registered.Public} (g : Geometry p imageArm k) :
    ∀ e ∈ traceAt k, Fits (k.code imageArm) ⟨.fetch, e.pc, e.width⟩ := by
  intro e mem
  obtain ⟨i, bound, pc, width⟩ := traceSite k e mem
  rw [pc, width]
  exact fitsAddress g.codeValid (i := 4*i) (width := 4) (by decide) (by change 4*i+4 ≤ 100; omega)

theorem traceReads (os : OS) (k : Registered.Public) : reads (traceAt k) = expectedReads os.profile k := by
  have lr := loopReads k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k)
  unfold reads at lr
  cases os <;> by_cases fit : k.fits <;>
    simp [traceAt, fit, beginTrace, headTrace, tailTrace, shortTrace, reads, ordinary, readAt, writeAt,
      expectedReads, OS.profile, Profile.stack, lr, List.append_assoc]

theorem payloadDivision (os : OS) {k : Registered.Public} (g : Geometry os.profile imageArm k) :
    k.requested / 8 = payloadWords k + 2 := by
  have length := payloadLength g
  have min : 16 ≤ k.requested := g.admitted.2.2.1
  omega

theorem traceWrites (os : OS) {k : Registered.Public} (g : Geometry os.profile imageArm k) :
    writes (traceAt k) = expectedWrites k := by
  by_cases fit : k.fits
  · have lw := loopWrites k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k)
    unfold writes at lw
    simp only [traceAt, if_pos fit, expectedWrites, writes, List.filterMap_append,
      beginTrace, headTrace, tailTrace, readAt, writeAt, ordinary, List.filterMap_cons, List.filterMap_nil,
      InstructionEvent.write, Option.elim, List.nil_append, lw, List.cons_append]
    rw [payloadDivision os g, show payloadWords k + 2 = (payloadWords k + 1) + 1 by omega]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (fun xs => (address k.actions k.actionOffset, 8) :: (address k.actions (k.actionOffset + 8), 8) :: (xs ++ [(address k.actions 16, 8), (k.output, 8)])) ?_
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, address_assoc, Nat.mul_succ]
    apply congrArg (address k.actions)
    omega
  · simp [traceAt, expectedWrites, fit, beginTrace, shortTrace, writes, readAt, ordinary]

theorem traceBound (os : OS) {k : Registered.Public} (g : Geometry os.profile imageArm k) :
    (traceAt k).length ≤ if k.fits then 19 + 4 * (k.requested / 8 - 2) else 9 := by
  by_cases fit : k.fits <;>
    simp [traceAt, fit, payloadDivision os g, beginTrace, headTrace, tailTrace,
      shortTrace, loopLength] <;> omega

theorem replayMatches {os : OS} {l : Load os.profile} {s : Input} {t : State}
    {trace : List InstructionEvent} {effects : List ExternalAction}
    (h : Entry os l s) (run : (registered os).execute l s trace effects t) :
    trace = traceAt (key (os := os) l s) ∧ effects = [] ∧
    reg t 0 = status ((key (os := os) l s).commit (currentKind s)) ∧
    Completed (key (os := os) l s) (currentKind s) s.cpu.mem.read8 t.mem.read8 ∧
    (registered os).abi l s t := by
  obtain ⟨u, uRun, stat, bytes, abi⟩ := reached h
  obtain ⟨traceEq, outEq⟩ := run.1.unique uRun
  cases outEq
  exact ⟨traceEq, run.2, stat, bytes, abi⟩

theorem full (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply equalOfRunFacts
  constructor
  · exact fun _ _ h => h.geometry
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := reached h
      exact ⟨_, [], t, run, rfl⟩
    · intro l s trace effects t h run
      rw [(replayMatches h run).1]
      exact traceBound os h.geometry
  · intro l s trace effects t h run
    exact (replayMatches h run).2.2.1
  · intro l s trace effects t h run
    exact (replayMatches h run).2.2.2.1
  · intro l l' s s' es es' effects effects' t t' il ir el er same
    obtain ⟨left, noLeft, _⟩ := replayMatches il el
    obtain ⟨right, noRight, _⟩ := replayMatches ir er
    refine ⟨?_, noLeft.trans noRight.symm⟩
    exact left.trans ((congrArg traceAt same).trans right.symm)
  · intro l s trace effects t h run
    rw [(replayMatches h run).1]
    exact ⟨traceFetch h.geometry, traceReads os _, traceWrites os h.geometry⟩
  · intro l s trace effects t h run
    exact run.2
  · intro l s trace effects t h run
    exact (replayMatches h run).2.2.2.2

theorem linux_equal : LinuxExpected := full .linux
theorem windows_equal : WindowsExpected := full .windows
theorem macos_equal : MacosExpected := full .macos

#print axioms linux_equal
#print axioms windows_equal
#print axioms macos_equal

end Quic.Action.ARM64
