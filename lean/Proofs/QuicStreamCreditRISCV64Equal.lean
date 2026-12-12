import Proofs.QuicStreamCreditRISCV64Result

noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private theorem plainAllowed {p : Public} (g : Geometry .linuxRV p) (i n : Nat)
    (fit : i+fetchWidth i n ≤ 138) (pos : 0 < fetchWidth i n) :
    Allowed .linuxRV p (plain p.entry i n) ∧ 0 < (plain p.entry i n).fetchWidth :=
  ⟨⟨fetch_fits _ g.codeValid pos fit, trivial, trivial⟩, pos⟩

private theorem readAllowed {p : Public} (g : Geometry .linuxRV p) (i n : Nat)
    (fit : i+fetchWidth i n ≤ 138) (pos : 0 < fetchWidth i n) (a : Baseline.Address)
    (h : a ∈ readAddresses p.buffers) : Allowed .linuxRV p (readAt p.entry i n a) ∧
    0 < (readAt p.entry i n a).fetchWidth :=
  ⟨⟨fetch_fits _ g.codeValid pos fit, .inl ⟨h,rfl⟩, trivial⟩, pos⟩

private theorem writeAllowed {p : Public} (g : Geometry .linuxRV p) (i n : Nat)
    (fit : i+fetchWidth i n ≤ 138) (pos : 0 < fetchWidth i n) (a : Baseline.Address)
    (h : a ∈ writeAddresses p.buffers) : Allowed .linuxRV p (writeAt p.entry i n a) ∧
    0 < (writeAt p.entry i n a).fetchWidth :=
  ⟨⟨fetch_fits _ g.codeValid pos fit, trivial, ⟨h,rfl⟩⟩, pos⟩

theorem traceAllowed {p : Public} (g : Geometry .linuxRV p) :
    ∀ a ∈ trace p, Allowed .linuxRV p a ∧ 0 < a.fetchWidth := by
  have before : ∀ a ∈ guardTrace p.entry p.buffers p.state.stream.flags, Allowed .linuxRV p a ∧ 0 < a.fetchWidth := by
    intro a h
    unfold guardTrace at h
    split at h
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact plainAllowed g _ _ (by decide) (by decide)
        | exact readAllowed g _ _ (by decide) (by decide) _ (by simp [readAddresses])
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact plainAllowed g _ _ (by decide) (by decide)
        | exact readAllowed g _ _ (by decide) (by decide) _ (by simp [readAddresses])
  have stageAccess (d : Side) (w : Word) (c : Credit) :
      ∀ a ∈ d.stageTrace p.entry p.buffers w c, Allowed .linuxRV p a ∧ 0 < a.fetchWidth := by
    intro a h
    simp only [Side.stageTrace, List.mem_append] at h
    rcases h with (loads | math) | stores
    · cases d <;> simp only [Side.loadTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at loads
      · rcases loads with rfl | rfl | rfl <;>
          first | exact readAllowed g _ _ (by decide) (by decide) _ (windowReadable .stream _)
                | exact readAllowed g _ _ (by decide) (by decide) _ (doneReadable .stream _)
                | exact readAllowed g _ _ (by decide) (by decide) _ (writeInRead _ _ (maxWritable .stream _))
      · rcases loads with rfl | rfl | rfl | rfl <;>
          first | exact readAllowed g _ _ (by decide) (by decide) _ (windowReadable .connection _)
                | exact plainAllowed g _ _ (by decide) (by decide)
                | exact readAllowed g _ _ (by decide) (by decide) _ (doneReadable .connection _)
                | exact readAllowed g _ _ (by decide) (by decide) _ (writeInRead _ _ (maxWritable .connection _))
    · unfold Side.mathTrace at math
      split at math
      · split at math <;>
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at math
        · rcases math with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact plainAllowed g _ _ (by cases d <;> decide) (by cases d <;> decide)
        · rcases math with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact plainAllowed g _ _ (by cases d <;> decide) (by cases d <;> decide)
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at math
        rcases math with rfl | rfl | rfl <;>
          exact plainAllowed g _ _ (by cases d <;> decide) (by cases d <;> decide)
    · split at stores
      · cases d <;> simp only [Side.commitTrace, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at stores
        · rcases stores with rfl | rfl | rfl | rfl <;>
            first | exact writeAllowed g _ _ (by decide) (by decide) _ (maxWritable .stream _)
                  | exact plainAllowed g _ _ (by decide) (by decide)
                  | exact writeAllowed g _ _ (by decide) (by decide) _ (flagWritable .stream _)
        · rcases stores with rfl | rfl | rfl | rfl <;>
            first | exact writeAllowed g _ _ (by decide) (by decide) _ (maxWritable .connection _)
                  | exact readAllowed g _ _ (by decide) (by decide) _ (writeInRead _ _ (flagWritable .connection _))
                  | exact plainAllowed g _ _ (by decide) (by decide)
                  | exact writeAllowed g _ _ (by decide) (by decide) _ (flagWritable .connection _)
      · simp at stores
  intro a h
  simp only [trace, List.mem_append] at h
  rcases h with ((hg | hs) | hc) | hr
  · exact before a hg
  · unfold streamPart at hs
    split at hs
    · exact stageAccess _ _ _ a hs
    · simp at hs
  · exact stageAccess _ _ _ a hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact plainAllowed g _ _ (by decide) (by decide)

theorem trace_bound (p : Public) : (trace p).length ≤ 43 := by
  simp only [trace, List.length_append]
  have early : (guardTrace p.entry p.buffers p.state.stream.flags).length ≤ 7 := by
    unfold guardTrace
    split <;> simp
  have stages (side : Side) (w : Word) (c : Credit) :
      (side.stageTrace p.entry p.buffers w c).length ≤ (match side with | .stream => 14 | .connection => 15) := by
    unfold Side.stageTrace Side.mathTrace
    cases side <;> split <;> split <;> split <;> simp [Side.loadTrace, Side.commitTrace]
  have stream : (streamPart p).length ≤ 14 := by
    unfold streamPart
    split
    · exact stages .stream _ _
    · simp
  have conn : (Side.connection.stageTrace p.entry p.buffers p.windows.connection p.state.connection).length ≤ 15 :=
    stages .connection _ _
  change _ + _ + _ + 2 ≤ 43
  omega

theorem installed_register_frame {s : Guest} {m : RAMMachine} (f : Frame s m) :
    preserved s {s with machine := m} := by
  intro rg pc npc x5 x6 x7 a0 a3 a4 a5 a6 a7
  by_cases a1 : rg = .x11
  · subst rg; exact f.2.1
  by_cases a2 : rg = .x12
  · subst rg; exact f.2.2
  apply f.1.1
  simp [ScratchRegister, pc, npc, x5, x6, x7, a0, a1, a2, a3, a4, a5, a6, a7]

theorem run_deterministic (l : Load .linuxRV) (s : Guest) (es fs : List Access) (t u : Guest)
    (left : registered.run l s es t) (right : registered.run l s fs u) : es = fs ∧ t = u := by
  obtain ⟨⟨m, rfl, lm, lpc⟩, lout⟩ := left
  obtain ⟨⟨n, rfl, rn, rpc⟩, rout⟩ := right
  obtain ⟨rfl, rfl⟩ := execute_deterministic lm rn lpc rpc lout rout
  exact ⟨rfl,rfl⟩

theorem canonical_execution {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    ∃ t, registered.run l s (trace (publicKey l s)) t ∧
      Completed registered l s (trace (publicKey l s)) t := by
  let p := publicKey l s
  obtain ⟨m, run, pc, mem, statusReg, fr⟩ := replay e
  have access := traceAllowed e.geometry
  have outside : ∀ a ∈ trace p, a.pc ≠ p.returnPC := by
    intro a ha eq
    have fit := (access a ha).1.1
    have width := (access a ha).2
    have low := fit.1
    have high := fit.2
    change (codeRegion .linuxRV p).base.toNat ≤ a.pc.toNat at low
    change a.pc.toNat + a.fetchWidth ≤ (codeRegion .linuxRV p).base.toNat + (codeRegion .linuxRV p).size at high
    apply e.returnOutside
    change (codeRegion .linuxRV p).Contains p.returnPC
    rw [← eq]
    exact ⟨low, by omega⟩
  let t : Guest := {s with machine := m}
  refine ⟨t, ⟨⟨m,rfl,run,pc⟩,outside⟩, ?_⟩
  refine ⟨?_, ?_, ?_, (fun a h => (access a h).1), ⟨pc, installed_register_frame fr⟩, trace_bound p, fr.1.1⟩
  · change (m.regs.get? .x10).getD 0 = status
    rw [statusReg]
    rfl
  · change readState (resultWord s m) p.buffers = _
    have wordEq : resultWord s m = resultWord s (finalMemory l s) := funext (resultWord_mem mem)
    rw [wordEq]
    exact finalMemory_agrees e
  · refine ⟨fr.1, ?_⟩
    intro a except
    change (m.mem[(s.physicalAt a).toNat]?).getD 0 = _
    rw [mem]
    exact finalMemory_frame e a except

theorem linux_equal : LinuxExpected := by
  refine equal_of_execution registered ?_ run_deterministic ?_
  · intro l s h
    obtain ⟨t, ran, done⟩ := canonical_execution h
    exact ⟨_, t, ran, done⟩
  · intro l l' s s' es es' t t' h h' left right same
    obtain ⟨_, first, _⟩ := canonical_execution h
    obtain ⟨_, second, _⟩ := canonical_execution h'
    exact (run_deterministic l s _ _ _ _ left first).1.trans
      ((congrArg trace same).trans (run_deterministic l' s' _ _ _ _ right second).1.symm)

end Quic.StreamCredit.RISCV64
