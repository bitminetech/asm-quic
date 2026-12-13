import Proofs.QuicDerSigGetRISCV64FirstReturn

set_option maxRecDepth 1000000
set_option maxHeartbeats 1200000

namespace Quic.DerSigGet.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.DerIntGet (Access address address_zero address_add region slice)
open Quic.DerIntGet.RISCV64 (reg traceRV traceSafe)
open Quic.Put24.Contract (Load)

theorem resultStatus (registration : RegisteredInteger) :
    Results registered fun l g _ t =>
      (registered.status t).toNat = (result (key l g)).1 := by
  intro l g es t h run
  let p := key l g
  obtain ⟨_, published, _, _⟩ := allPublications h registration run
  change Publication p g t.machine at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, show Quic.DerSigGet.RISCV64.short p from short, if_true] at published
    have result := published.1
    change (reg t.machine .x10).toNat = (Quic.DerSigGet.result p).1
    rw [result]
    simp [Quic.DerSigGet.result, reference, short]
  · simp only [Publication, if_neg (show ¬ Quic.DerSigGet.RISCV64.short p from short)] at published
    have outcome := published
    change (reg t.machine .x10).toNat = (result p).1
    rw [outcome.1]
    simp [result, reference, short]

theorem statusCapacity (registration : RegisteredInteger) :
    Results registered fun l g _ t =>
      registered.status t = 1 ↔
        (key l g).foundCapacity < 8 ∨ (key l g).signatureCapacity < 64 := by
  intro l g es t h run
  let p := key l g
  obtain ⟨_, published, _, _⟩ := allPublications h registration run
  change Publication p g t.machine at published
  change reg t.machine .x10 = 1 ↔ p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, show Quic.DerSigGet.RISCV64.short p from short, if_true] at published
    have status := published.1
    simp [status, short]
  · simp only [Publication, if_neg (show ¬ Quic.DerSigGet.RISCV64.short p from short)] at published
    have outcome := published
    simp [outcome.1, short]

theorem statusCommit (registration : RegisteredInteger) :
    Results registered fun l g _ t =>
      registered.status t = 0 ↔ ((result (key l g)).2).isSome := by
  intro l g es t h run
  let p := key l g
  obtain ⟨_, published, _, _⟩ := allPublications h registration run
  change Publication p g t.machine at published
  change reg t.machine .x10 = 0 ↔ ((result p).2).isSome
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, show Quic.DerSigGet.RISCV64.short p from short, if_true] at published
    have status := published.1
    simp [result, reference, status, short]
  · simp only [Publication, if_neg (show ¬ Quic.DerSigGet.RISCV64.short p from short)] at published
    have outcome := published
    simp [result, reference, outcome.1, short]

theorem rollbackOnShort (registration : RegisteredInteger) :
    Results registered fun l g _ t =>
      registered.status t ≠ 0 → ∀ a, ¬(key l g).stackWritable.Contains a →
        liveByte t t.machine a = liveByte g g.machine a := by
  intro l g es t h run nonzero a outside
  let p := key l g
  obtain ⟨_, published, _, _⟩ := allPublications h registration run
  change Publication p g t.machine at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, show Quic.DerSigGet.RISCV64.short p from short, if_true] at published
    rw [run.1]
    exact published.2 a outside
  · simp only [Publication, if_neg (show ¬ Quic.DerSigGet.RISCV64.short p from short)] at published
    exact (nonzero published.1).elim

theorem checkedOutputs (registration : RegisteredInteger) : Output registered := by
  intro l g es t h run
  let p := key l g
  obtain ⟨_, published, _, _⟩ := allPublications h registration run
  change Publication p g t.machine at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · have no := (show (result p).2 = none from by simp [result, reference, short])
    simp only [Publication, show Quic.DerSigGet.RISCV64.short p from short, if_true] at published
    refine ⟨?_, fun a _ off => by rw [run.1]; exact published.2 a off,
      (allPublications h registration run).2.2.2.2.2⟩
    intro v outcome
    change (result p).2 = some v at outcome
    rw [no] at outcome
    contradiction
  · simp only [Publication, if_neg (show ¬ Quic.DerSigGet.RISCV64.short p from short)] at published
    have value : (result p).2 = some (read p.bytes) := by
      unfold result reference
      rw [if_neg short, List.take_of_length_le (Nat.le_of_eq h.geometry.captured)]
    refine ⟨?_, ?_, (allPublications h registration run).2.2.2.2.2⟩
    · intro v outcome
      change (result p).2 = some v at outcome
      have equal := Option.some.inj (value.symm.trans outcome)
      subst v
      rw [run.1]
      exact ⟨published.2.1.found, published.2.1.first, published.2.1.second⟩
    · intro a absent offStack
      rw [run.1]
      apply published.2.2
      intro changed
      change ¬Published p a at absent
      rw [Published, value] at absent
      exact changed.elim offStack absent

theorem exactPublicTrace (registration : RegisteredInteger) : PublicTrace registered := by
  intro l g es t l' g' es' t' h h' same run run'
  obtain ⟨left, _⟩ := allPublications h registration run
  obtain ⟨right, _⟩ := allPublications h' registration run'
  change key l g = key l' g' at same
  exact left.trans ((congrArg publicTrace same).trans right.symm)

theorem exactTiming (registration : RegisteredInteger) : PublicTiming registered := by
  intro charge l g es t l' g' es' t' h h' same run run'
  rw [exactPublicTrace registration l g es t l' g' es' t' h h' same run run']

private theorem mappedBit (g : Invocation) (m : RAMMachine) (a : Address) (n i j : Nat)
    (within : i < n) (bit : j < 8) :
    (mappedBytes (view g m) a n).getLsbD (8 * i + j) =
      (liveByte g m (address a i)).getLsbD j := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have eq : i = 0 := by omega
      subst i
      simp only [mappedBytes, Nat.mul_zero, Nat.zero_add, address_zero]
      rfl
    | succ n =>
      rw [mappedBytes, BitVec.getLsbD_append]
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, if_pos bit, address_zero]
        rfl
      | succ i =>
        have index : 8 * (i + 1) + j - 8 = 8 * i + j := by omega
        rw [if_neg (by omega : ¬ 8 * (i + 1) + j < 8), index, ih (a + 1#64) i (by omega)]
        congr 1
        rw [show i + 1 = 1 + i from Nat.add_comm _ _, ← address_add a 1 i]
        rfl

private theorem wordSlice {m t : Invocation} {a : Address} (same : word m a = word t a) :
    slice (liveByte m m.machine) a 8 = slice (liveByte t t.machine) a 8 := by
  unfold slice
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have bound : i < 8 := List.mem_range.mp hi
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  have eq := congrArg (fun w : BitVec 64 => w.getLsbD (8 * i + j)) same
  dsimp only [word] at eq
  rwa [mappedBit m m.machine a 8 i j bound hj, mappedBit t t.machine a 8 i j bound hj] at eq

theorem outputsIndependent (registration : RegisteredInteger) : Independent registered := by
  intro l g es t l' g' es' t' h h' same run run'
  have first := (checkedOutputs registration l g es t h run).1
  have second := (checkedOutputs registration l' g' es' t' h' run').1
  rw [← same] at second ⊢
  let p := key l g
  change Publications registered t p = Publications registered t' p
  cases value : (result p).2 with
  | none => simp [Publications, value]
  | some v =>
    have out := first v value
    have out' := second v value
    have foundSame : word t p.found = word t' p.found :=
      out.1.trans out'.1.symm
    have words := wordSlice foundSame
    have r : v.r.toList.map (fun _ => (p.signature, slice (liveByte t t.machine) p.signature 32)) =
        v.r.toList.map (fun _ => (p.signature, slice (liveByte t' t'.machine) p.signature 32)) := by
      cases r : v.r with
      | none => simp
      | some bytes =>
        have a : slice (liveByte t t.machine) p.signature 32 = bytes := out.2.1 bytes r
        have b : slice (liveByte t' t'.machine) p.signature 32 = bytes := out'.2.1 bytes r
        rw [a, b]
    have s : v.s.toList.map (fun _ => (address p.signature 32, slice (liveByte t t.machine) (address p.signature 32) 32)) =
        v.s.toList.map (fun _ => (address p.signature 32, slice (liveByte t' t'.machine) (address p.signature 32) 32)) := by
      cases s : v.s with
      | none => simp
      | some bytes =>
        have a : slice (liveByte t t.machine) (address p.signature 32) 32 = bytes := out.2.2 bytes s
        have b : slice (liveByte t' t'.machine) (address p.signature 32) 32 = bytes := out'.2.2 bytes s
        rw [a, b]
    simp only [Publications, value, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, registered]
    change [(p.found, slice (liveByte t t.machine) p.found 8)] ++ _ ++ _ =
      [(p.found, slice (liveByte t' t'.machine) p.found 8)] ++ _ ++ _
    rw [words, r, s]

private theorem headerLength (p : Public) : (headerTrace p).length ≤ 22 := by
  have c : (capacityTrace p).length ≤ 8 := by
    unfold capacityTrace
    split <;> simp [prologueTrace]
  have n : (countTrace p).length ≤ 5 := by
    unfold countTrace
    split <;> simp
  have parsed : (sequenceTrace p).length ≤ 6 := by
    unfold sequenceTrace
    split <;> simp [tagTrace, lengthTrace]
  unfold headerTrace
  split <;> simp only [List.length_append, List.length_nil, saveArgsTrace, List.length_cons] <;> omega

theorem traceLength (p : Public) : (publicTrace p).length ≤ 576 := by
  have head := headerLength p
  have first := Quic.DerIntGet.RISCV64.traceBound (integerPublic p (address p.entry 128) 2 0)
  have second := Quic.DerIntGet.RISCV64.traceBound (integerPublic p (address p.entry 164) (integerNext p 2) 32)
  unfold publicTrace
  split
  · unfold sizingTrace capacityTrace
    split <;> simp [prologueTrace, returnTrace]
  · split
    · simp [fullRejectTrace, rejectTrace, publicationTrace, returnTrace]
      omega
    · unfold acceptedTrace
      simp only [List.length_append]
      split
      · simp [firstCallTrace, firstIntegerTrace, firstSetupTrace, nextTrace, rejectTrace, publicationTrace, returnTrace]
        omega
      · have check : (finishTrace p (integerNext p (integerNext p 2))).length ≤ 11 := by
          unfold finishTrace
          split <;> simp [endTrace, successTrace, rejectTrace, publicationTrace, returnTrace]
        simp [firstCallTrace, firstSetupTrace, firstIntegerTrace, secondCallTrace, secondSetupTrace,
          secondIntegerTrace, nextTrace]
        omega

theorem boundedReturns (registration : RegisteredInteger) : Bounded registered := by
  constructor
  · intro l g entry
    obtain ⟨t, run, _, _, _⟩ := publicationWitness entry registration
    exact ⟨_, t, run⟩
  · intro l g es t entry run
    obtain ⟨trace, _⟩ := allPublications entry registration run
    rw [trace]
    exact traceLength _

private theorem integerOrdinary {l : Load .linuxRV} {g : Invocation} (h : Loaded l g)
    {start slot resume : Nat} (enough : 64 ≤ (key l g).signatureCapacity)
    (atSlot : slot = 0 ∨ slot = 32) (atReturn : resume = 128 ∨ resume = 164) :
    let p := key l g
    ∀ e ∈ traceRV (integerPublic p (address p.entry resume) start slot),
      e.pc ∈ Quic.DerIntGet.RISCV64.sites.map (address p.integerEntry) := by
  let p := key l g
  have inner := integerGeometry (start := start) h.geometry h.stackAligned enough atSlot atReturn rfl
  dsimp only
  intro e he
  obtain ⟨i, mem, atSite⟩ := (traceSafe inner e he).1
  exact List.mem_map.mpr ⟨i, mem, atSite.symm⟩

theorem noInteraction (registration : RegisteredInteger) : Interaction registered := by
  intro l g es t h run
  let p := key l g
  obtain ⟨trace, _⟩ := allPublications h registration run
  have wrapper {events} (known : Sites p events) :
      ∀ e ∈ events, e.pc ∈ registered.ordinary p :=
    fun e he => List.mem_append_left _ (known e he)
  have ordinary : ∀ e ∈ publicTrace p, e.pc ∈ registered.ordinary p := by
    unfold publicTrace
    by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
    · rw [if_pos (show Quic.DerSigGet.RISCV64.short p from short)]
      exact wrapper (sizingSites p)
    · rw [if_neg (show ¬ Quic.DerSigGet.RISCV64.short p from short)]
      split
      · exact wrapper (appendSites (headerSites p) (rejectSites p))
      · have enough : 64 ≤ p.signatureCapacity := Nat.le_of_not_gt (fun e => short (Or.inr e))
        exact acceptedTraceAll (fun _ => wrapper)
          (fun e he => List.mem_append_right _ (integerOrdinary h enough (Or.inl rfl) (Or.inl rfl) e he))
          (fun e he => List.mem_append_right _ (integerOrdinary h enough (Or.inr rfl) (Or.inr rfl) e he))
  rw [trace]
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  exact if_pos (ordinary e he)

theorem mappedCallees (registration : RegisteredInteger) : Results registered registered.mappedCalls := by
  intro l g es t h run
  exact (allPublications h registration run).2.2.1

theorem checkedABI (registration : RegisteredInteger) :
    Results registered fun l s _ t => registered.abi l s t := by
  intro l g es t h run
  exact (allPublications h registration run).2.2.2

end Quic.DerSigGet.RISCV64
