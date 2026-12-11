import Expected.QuicCrxTouchesBaseline
import Proofs.QuicCrxTouchesScan
import Std.Tactic.BVDecide

namespace Quic.CrxTouches.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load LoadPreserved Event Profile)

theorem loadPreserved (p : Profile) : LoadPreserved p := by
  intro load
  rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
  ac_rfl

theorem addInRegion (r : Region) (offset width : Nat) (valid : r.Valid)
    (fits : offset + width ≤ r.size) (positive : 0 < width) :
    Fits r ⟨.read, r.base + BitVec.ofNat 64 offset, width⟩ := by
  have capacity := r.base.isLt
  have inside : offset < 2 ^ 64 := by unfold Region.Valid at valid; omega
  have linear : (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside,
      Nat.mod_eq_of_lt (by unfold Region.Valid at valid; omega)]
  simp only [Fits, linear]
  omega

theorem addressInRegion (r : Region) (offset : Nat) (h : offset < r.size) (valid : r.Valid) :
    r.Contains (r.base + BitVec.ofNat 64 offset) := by
  have fit := addInRegion r offset 1 valid (by omega) (by decide)
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 offset).toNat ∧
    (r.base + BitVec.ofNat 64 offset).toNat + 1 ≤ r.base.toNat + r.size at fit
  exact ⟨fit.1, by change _ < r.base.toNat + r.size; omega⟩

theorem addressIndexEq (base : Address) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (eq : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have same : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have h := congrArg BitVec.toNat same
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

theorem withinLoan {p : Profile} (k : Public) (loan : Loans p k)
    (offset width : Nat) (fit : offset + width ≤ 72) (pos : 0 < width) :
    safe p k ⟨.read, k.received + BitVec.ofNat 64 offset, width⟩ :=
  ⟨pos, Or.inl (addInRegion k.receivedLoan offset width loan.received fit pos)⟩

theorem withinQuery {p : Profile} (k : Public) (loan : Loans p k)
    (offset width : Nat) (fit : offset + width ≤ 16) (pos : 0 < width) :
    safe p k ⟨.read, k.query + BitVec.ofNat 64 offset, width⟩ :=
  ⟨pos, Or.inr (Or.inl (addInRegion k.queryLoan offset width loan.query fit pos))⟩

theorem writeOutput (p : Profile) (k : Public) : safe p k ⟨.write, k.output, 8⟩ := by
  simp [safe, Fits, Public.outputLoan]

theorem outputContains (k : Public) (valid : k.outputLoan.Valid) (addr : Address) :
    k.outputLoan.Contains addr ↔ (addr-k.output).toNat < 8 := by
  have within : k.output.toNat + 8 ≤ 2 ^ 64 := valid
  constructor
  · intro mem
    obtain ⟨lo, hi⟩ := mem
    change k.output.toNat ≤ addr.toNat at lo
    change addr.toNat < k.output.toNat + 8 at hi
    rw [BitVec.toNat_sub_of_le lo]
    omega
  · intro dst
    let i := (addr - k.output).toNat
    have address : addr = k.output + BitVec.ofNat 64 i := by
      unfold i
      rw [BitVec.ofNat_toNat]
      bv_omega
    have noWrap := addInRegion k.outputLoan i 1 valid (by change i + 1 ≤ 8; omega)
      (by decide)
    change k.output.toNat ≤ (k.output + BitVec.ofNat 64 i).toNat ∧
      (k.output + BitVec.ofNat 64 i).toNat + 1 ≤ k.output.toNat + 8 at noWrap
    rw [address]
    change k.output.toNat ≤ _ ∧ _ < k.output.toNat + 8
    exact ⟨noWrap.1, by omega⟩

def Deterministic {S : Type} (step : S → Obs → S → Prop) : Prop :=
  ∀ s a b t u, step s a t → step s b u → a = b ∧ t = u

/-- Every successful prefix agrees with the terminating witness. -/
theorem Chain.prefixOf {S : Type} {step : S → Obs → S → Prop} (det : Deterministic step)
    {start finish : S} {whole : List Obs} (run : Chain step start whole finish)
    (stop : ∀ o t, ¬ step finish o t)
    {part : List Obs} {mid : S} (partRun : Chain step start part mid) :
    ∃ suffix, whole = part ++ suffix ∧ Chain step mid suffix finish := by
  induction run generalizing part mid with
  | nil s =>
    cases partRun with
    | nil => exact ⟨[], rfl, .nil s⟩
    | next h _ => exact (stop _ _ h).elim
  | @next s t u o os hop tail ih =>
    cases partRun with
    | nil => exact ⟨o :: os, rfl, .next hop tail⟩
    | next h more =>
      obtain ⟨rfl, rfl⟩ := det s _ _ _ _ hop h
      obtain ⟨suffix, eq, follow⟩ := ih stop more
      exact ⟨suffix, congrArg (o :: ·) eq, follow⟩

theorem Chain.done {S : Type} {step : S → Obs → S → Prop} {s t : S}
    {tail : List Obs} (run : Chain step s tail t)
    (stop : ∀ o u, ¬ step s o u) : tail = [] ∧ s = t := by
  cases run with
  | nil => exact ⟨rfl, rfl⟩
  | next h _ => exact (stop _ _ h).elim

structure Certificate {p : Profile} (m : Model p) (load : Load p) (c : m.Invocation)
    (trace : List Obs) (t : m.State) : Prop where
  run : Runs m load c trace t
  done : m.complete load c t
  output : m.after c t = resultBytes (m.before c) (m.key load c).args
  status : m.status t = 0
  abi : m.abi load c t
  safe : ∀ o ∈ trace, safe p (m.key load c) o.fetch ∧ ∀ e ∈ o.data, safe p (m.key load c) e
  internal : trace.flatMap Obs.effects = []
  bounded : trace.length ≤ m.bound

/-- Assemble the independent baseline from a concrete trace witness, determinism,
    a genuine return boundary, and public dependence of the witness plan. -/
theorem equalOfPlans {p : Profile} (m : Model p)
    (plan : Load p → m.Invocation → List Obs)
    (det : ∀ load c, Entered m load c → Deterministic (m.step load c))
    (stop : ∀ load c t, Entered m load c → m.complete load c t →
      ∀ o u, ¬ m.step load c t o u)
    (witness : ∀ load c, Entered m load c → ∃ t, Certificate m load c (plan load c) t)
    (planPublic : ∀ load other a b, Entered m load a → Entered m other b →
      Agreement m load other a b → plan load a = plan other b) :
    Equal (requirements m) := by
  have completed load c trace t (entered : Entered m load c) (run : Runs m load c trace t)
      (done : m.complete load c t) : trace = plan load c ∧ Certificate m load c trace t := by
    obtain ⟨u, cert⟩ := witness load c entered
    obtain ⟨suffix, traceEq, rest⟩ := cert.run.prefixOf (det load c entered)
      (stop load c u entered cert.done) run
    obtain ⟨rfl, rfl⟩ := rest.done (stop load c t entered done)
    simp only [List.append_nil] at traceEq
    exact ⟨traceEq.symm, traceEq ▸ cert⟩
  have prefixSafe load c trace t (entered : Entered m load c) (run : Runs m load c trace t) :
      ∃ u, Certificate m load c (plan load c) u ∧ ∃ tail, plan load c = trace ++ tail := by
    obtain ⟨u, cert⟩ := witness load c entered
    obtain ⟨tail, eq, _⟩ := cert.run.prefixOf (det load c entered) (stop load c u entered cert.done) run
    exact ⟨u, cert, tail, eq⟩
  have ret : Completed m (fun _ _ _ t => m.status t = 0) := by
    intro load c trace t entered run done
    exact (completed load c trace t entered run done).2.status
  have abi : Completed m (fun load c _ t => m.abi load c t) := by
    intro load c trace t entered run done
    exact (completed load c trace t entered run done).2.abi
  have output : MatchOutput m := by
    intro load c trace t entered run done
    exact (completed load c trace t entered run done).2.output
  have independent : OutputIndependent m := by
    intro load other a b ta tb sa sb ea eb same ra rb da db addr inside
    rw [output load a ta sa ea ra da, output other b tb sb eb rb db, ← same.1]
    have dst := (outputContains _ ea.2.1.output addr).mp inside
    have valueEq : value (m.before a) (m.key load a).args = value (m.before b) (m.key load a).args := by
      unfold value
      simp only [← scan_result, scan_public _ _ _ same.2]
    simp only [resultBytes, write64, Public.args] at valueEq ⊢
    rw [if_pos dst, if_pos dst, valueEq]
  have memory : MemorySafe m := by
    constructor
    · intro load c trace t entered run e member
      obtain ⟨u, cert, tail, eq⟩ := prefixSafe load c trace t entered run
      apply cert.safe e
      rw [eq]
      exact List.mem_append_left tail member
    · intro load c trace t entered run done addr outside
      rw [output load c trace t entered run done]
      have h : ¬ (addr-(m.key load c).output).toNat < 8 :=
        fun hi => outside ((outputContains _ entered.2.1.output addr).mpr hi)
      simp only [resultBytes, write64, Public.args, if_neg h]
  have rollback : Completed m (fun _ c _ t => m.status t ≠ 0 → m.after c t = m.before c) := by
    intro load c trace t entered run done failed
    exact (failed (ret load c trace t entered run done)).elim
  have noEffects : NoEffects m := by
    intro load c trace t entered run
    obtain ⟨u, cert, tail, eq⟩ := prefixSafe load c trace t entered run
    have h := cert.internal
    rw [eq, List.flatMap_append, List.append_eq_nil_iff] at h
    exact h.1
  have termination : Terminates m := by
    constructor
    · intro load c entered
      obtain ⟨t, cert⟩ := witness load c entered
      exact ⟨_, t, cert.run, cert.done⟩
    · intro load c trace t entered run
      obtain ⟨u, cert, tail, eq⟩ := prefixSafe load c trace t entered run
      have h := cert.bounded
      rw [eq, List.length_append] at h
      omega
  have tracePublic : Paired m (fun _ _ a _ b _ => a = b) := by
    intro load other a b ta tb sa sb ea eb same ra rb da db
    rw [(completed load a ta sa ea ra da).1, (completed other b tb sb eb rb db).1]
    exact planPublic load other a b ea eb same
  have time : Paired m (fun _ _ a _ b _ => ∀ c f, duration c f a = duration c f b) := by
    intro load other a b ta tb sa sb ea eb same ra rb da db
    rw [tracePublic load other a b ta tb sa sb ea eb same ra rb da db]
    intro _ _
    rfl
  exact {
    referenceStatus := ret
    sufficientCapacity := ret
    referenceOutput := output
    priorContentsIndependent := independent
    rollback := rollback
    commitPropagation := ret
    memoryBounds := memory
    resourceOwnership := ⟨memory, noEffects⟩
    lifetime := ⟨termination, noEffects⟩
    noBorrowedPendingAccess := noEffects
    cancellationSafety := noEffects
    noDoubleRelease := noEffects
    transferredObligations := noEffects
    calleePreconditions := noEffects
    callingConvention := ⟨loadPreserved p, abi⟩
    concurrency := ⟨memory, noEffects⟩
    memoryOrdering := noEffects
    terminationAndBounds := termination
    progressAssumptions := ⟨termination, noEffects⟩
    confidentialityClassification := ⟨output, independent⟩
    publicControlAndAddresses := tracePublic
    callerConfidentialityObligations := tracePublic
    timingModel := time
    permittedDisclosure := ⟨output, independent⟩
    otherTimingClaims := time
    interactionReference := noEffects
    effectPaths := ⟨rollback, noEffects⟩
    queuedOwnership := noEffects
    integrationClaims := noEffects }

end Quic.CrxTouches.Registered
