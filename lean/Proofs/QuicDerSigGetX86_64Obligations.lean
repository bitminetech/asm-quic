import Proofs.QuicDerSigGetX86_64FirstReturn

set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero address_add region slice)
open Quic.Put24.Contract (Load)

variable {os : OS}

theorem resultStatus (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      ((registered os).status t).toNat = (result (key (os := os) l g.cpu)).1 := by
  intro l g es t h run
  let p := key (os := os) l g.cpu
  obtain ⟨_, published, _, _⟩ := allPublications h reg run
  change Publication p g.cpu.mem t.cpu at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    have result := published.1
    change (t.cpu.regs.rax).toNat = (Quic.DerSigGet.result p).1
    rw [result]
    simp [Quic.DerSigGet.result, reference, short]
  · simp only [Publication, if_neg short] at published
    have outcome := published
    change (t.cpu.regs.rax).toNat = (result p).1
    rw [outcome.1.status]
    simp [result, reference, short]

theorem statusCapacity (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      (registered os).status t = 1 ↔
        (key (os := os) l g.cpu).foundCapacity < 8 ∨ (key (os := os) l g.cpu).signatureCapacity < 64 := by
  intro l g es t h run
  let p := key (os := os) l g.cpu
  obtain ⟨_, published, _, _⟩ := allPublications h reg run
  change Publication p g.cpu.mem t.cpu at published
  change t.cpu.regs.rax = 1 ↔ p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    have status := published.1
    simp [status, short]
  · simp only [Publication, if_neg short] at published
    have outcome := published
    simp [outcome.1.status, short]

theorem statusCommit (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      (registered os).status t = 0 ↔ ((result (key (os := os) l g.cpu)).2).isSome := by
  intro l g es t h run
  let p := key (os := os) l g.cpu
  obtain ⟨_, published, _, _⟩ := allPublications h reg run
  change Publication p g.cpu.mem t.cpu at published
  change t.cpu.regs.rax = 0 ↔ ((result p).2).isSome
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    have status := published.1
    simp [result, reference, status, short]
  · simp only [Publication, if_neg short] at published
    have outcome := published
    simp [result, reference, outcome.1.status, short]

theorem rollbackOnShort (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      (registered os).status t ≠ 0 → ∀ a, ¬(key (os := os) l g.cpu).stackWritable.Contains a →
        t.cpu.mem.read a = g.cpu.mem.read a := by
  intro l g es t h run nonzero a outside
  let p := key (os := os) l g.cpu
  obtain ⟨_, published, _, _⟩ := allPublications h reg run
  change Publication p g.cpu.mem t.cpu at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    exact by rw [published.2]
  · simp only [Publication, if_neg short] at published
    exact (nonzero published.1.status).elim

theorem checkedOutputs (reg : RegisteredInteger os) : Output (registered os) := by
  intro l g es t h run
  let p := key (os := os) l g.cpu
  obtain ⟨_, published, _, _⟩ := allPublications h reg run
  change Publication p g.cpu.mem t.cpu at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · have no := (show (result p).2 = none from by simp [result, reference, short])
    simp only [Publication, if_pos short] at published
    refine ⟨?_, fun a _ _ => by change t.cpu.mem.read a = g.cpu.mem.read a; rw [published.2],
      by rw [run.2.2.2]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
    intro v outcome
    change (result p).2 = some v at outcome
    rw [no] at outcome
    contradiction
  · simp only [Publication, if_neg short] at published
    have value : (result p).2 = some (read p.bytes) := by
      unfold result reference
      rw [if_neg short, List.take_of_length_le (Nat.le_of_eq h.geometry.captured)]
    refine ⟨?_, ?_, by rw [run.2.2.2]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
    · intro v outcome
      change (result p).2 = some v at outcome
      have equal := Option.some.inj (value.symm.trans outcome)
      subst v
      exact ⟨published.1.found, published.1.r, published.1.s⟩
    · intro a absent offStack
      apply published.2
      intro changed
      change ¬Published p a at absent
      rw [Published, value] at absent
      exact changed.elim offStack absent

theorem exactPublicTrace (reg : RegisteredInteger os) : PublicTrace (registered os) := by
  intro l g es t l' g' es' t' h h' same run run'
  obtain ⟨left, _⟩ := allPublications h reg run
  obtain ⟨right, _⟩ := allPublications h' reg run'
  change key (os := os) l g.cpu = key (os := os) l' g'.cpu at same
  exact left.trans ((congrArg publicTrace same).trans right.symm)

theorem exactTiming (reg : RegisteredInteger os) : PublicTiming (registered os) := by
  intro charge l g es t l' g' es' t' h h' same run run'
  rw [exactPublicTrace reg l g es t l' g' es' t' h h' same run run']

private theorem readNBit (m : Mem) (a : Address) (n i j : Nat) (within : i < n)
    (iByte : i < 8) (bit : j < 8) :
    (m.readN a n).getLsbD (8*i+j) = (m.read (address a i)).getLsbD j := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    change ((m.readN (a+1) n <<< 8) ||| (m.read a).setWidth 64).getLsbD (8*i+j) = _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases i with
    | zero =>
      simp [show ¬ 8 ≤ j by omega, show j < 64 by omega]
    | succ i =>
      have inWord : 8*(i+1)+j < 64 := by omega
      have afterByte : 8 ≤ 8*(i+1)+j := by omega
      have noByte : (m.read a).getLsbD (8*(i+1)+j) = false :=
        BitVec.getLsbD_of_ge _ _ afterByte
      simp [inWord, show ¬ 8*(i+1)+j < 8 by omega, noByte]
      have index : 8*(i+1)+j-8 = 8*i+j := by omega
      rw [index, ih (a+1#64) i (by omega) (by omega)]
      congr 1
      rw [show i+1 = 1+i from Nat.add_comm _ _, ← address_add a 1 i]
      rfl

private theorem wordSlice {m t : Mem} {a : Address} (same : m.readSize .q a = t.readSize .q a) :
    slice m.read a 8 = slice t.read a 8 := by
  unfold slice
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have bound : i < 8 := List.mem_range.mp hi
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  have eq := congrArg (fun w : BitVec 64 => w.getLsbD (8*i+j)) same
  change (m.readN a 8).getLsbD (8*i+j) = (t.readN a 8).getLsbD (8*i+j) at eq
  rwa [readNBit m a 8 i j bound bound hj, readNBit t a 8 i j bound bound hj] at eq

theorem outputsIndependent (reg : RegisteredInteger os) : Independent (registered os) := by
  intro l g es t l' g' es' t' h h' same run run'
  have first := (checkedOutputs reg l g es t h run).1
  have second := (checkedOutputs reg l' g' es' t' h' run').1
  rw [← same] at second ⊢
  let p := key (os := os) l g.cpu
  change Publications (registered os) t p = Publications (registered os) t' p
  cases value : (result p).2 with
  | none => simp [Publications, value]
  | some v =>
    have out := first v value
    have out' := second v value
    have foundSame : t.cpu.mem.readSize .q p.found = t'.cpu.mem.readSize .q p.found :=
      out.1.trans out'.1.symm
    have words := wordSlice foundSame
    have r : v.r.toList.map (fun _ => (p.signature, slice t.cpu.mem.read p.signature 32)) =
        v.r.toList.map (fun _ => (p.signature, slice t'.cpu.mem.read p.signature 32)) := by
      cases r : v.r with
      | none => simp
      | some bytes =>
        have a : slice t.cpu.mem.read p.signature 32 = bytes := out.2.1 bytes r
        have b : slice t'.cpu.mem.read p.signature 32 = bytes := out'.2.1 bytes r
        rw [a, b]
    have s : v.s.toList.map (fun _ => (address p.signature 32, slice t.cpu.mem.read (address p.signature 32) 32)) =
        v.s.toList.map (fun _ => (address p.signature 32, slice t'.cpu.mem.read (address p.signature 32) 32)) := by
      cases s : v.s with
      | none => simp
      | some bytes =>
        have a : slice t.cpu.mem.read (address p.signature 32) 32 = bytes := out.2.2 bytes s
        have b : slice t'.cpu.mem.read (address p.signature 32) 32 = bytes := out'.2.2 bytes s
        rw [a, b]
    simp only [Publications, value, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, registered]
    change [(p.found, slice t.cpu.mem.read p.found 8)] ++ _ ++ _ =
      [(p.found, slice t'.cpu.mem.read p.found 8)] ++ _ ++ _
    rw [words, r, s]

private theorem headerLength (p : Public) : (headerTrace p).length ≤ 19 := by
  have c : (capacityTrace p).length ≤ 5 := by
    unfold capacityTrace
    split <;> simp
  have n : (countTrace p).length ≤ 4 := by
    unfold countTrace
    split <;> simp
  have parsed : (tagTrace p ++
      if (p.bytes[0]?.getD 0).toBitVec.toNat = 48 then lengthTrace p else []).length ≤ 6 := by
    split <;> simp [tagTrace, lengthTrace]
  unfold headerTrace
  simp only [List.length_append]
  split <;> simp only [saveTrace, List.length_nil, List.length_cons] <;> omega

theorem traceLength (p : Public) : (publicTrace p).length ≤ 576 := by
  have head := headerLength p
  have first := Quic.DerIntGet.X86_64.traceBound (integerPublic p (address p.entry 126) 2 0)
  have second := Quic.DerIntGet.X86_64.traceBound (integerPublic p (address p.entry 168) (integerNext p 2) 32)
  unfold publicTrace
  split
  · unfold sizingTrace capacityTrace
    split <;> simp
  · split
    · simp [rejectTrace, rejectMarkerTrace, publicationTrace]
      omega
    · unfold acceptedTrace
      simp only [List.length_append]
      split
      · simp [firstCallTrace, firstIntegerTrace, firstSetupTrace, nextGateTrace, rejectMarkerTrace, publicationTrace]
        omega
      · have check : (finishTrace p (decide (integerNext p (integerNext p 2) = p.count))).length ≤ 5 := by
          unfold finishTrace
          split <;> simp [rejectMarkerTrace]
        simp [firstCallTrace, firstSetupTrace, firstIntegerTrace, secondCallTrace, secondSetupTrace,
          secondIntegerTrace, nextGateTrace, publicationTrace]
        omega

theorem boundedReturns (reg : RegisteredInteger os) : Bounded (registered os) := by
  constructor
  · intro l g entry
    obtain ⟨t, run, _, _, _⟩ := publicationWitness entry reg
    exact ⟨_, t, run⟩
  · intro l g es t entry run
    obtain ⟨trace, _⟩ := allPublications entry reg run
    rw [trace]
    exact traceLength _

private theorem integerOrdinary {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {start slot resume : Nat} (enough : 64 ≤ (key (os := os) l g.cpu).signatureCapacity)
    (atSlot : slot = 0 ∨ slot = 32) (atReturn : resume = 126 ∨ resume = 168) :
    let p := key (os := os) l g.cpu
    ∀ e ∈ Quic.DerIntGet.X86_64.traceX86 (integerPublic p (address p.entry resume) start slot),
      e.pc ∈ Quic.DerIntGet.X86_64.ordinary p.integerEntry := by
  let p := key (os := os) l g.cpu
  have inner := integerGeometry (start := start) h.geometry h.stackAligned enough atSlot atReturn rfl
  dsimp only
  intro e he
  obtain ⟨i, bound, atSite⟩ := (Quic.DerIntGet.X86_64.traceSafe inner (stackSizes os) e he).1
  rw [atSite]
  have hi : i < Quic.DerIntGet.X86_64.offsets.length := by exact bound
  exact List.mem_map.mpr ⟨Quic.DerIntGet.X86_64.offsets[i], List.getElem_mem hi, by
    simp [Quic.DerIntGet.X86_64.instructionSite, getElem!_pos, hi]
    rfl⟩

theorem noInteraction (reg : RegisteredInteger os) : Interaction (registered os) := by
  intro l g es t h run
  let p := key (os := os) l g.cpu
  obtain ⟨trace, _⟩ := allPublications h reg run
  have wrapper {events} (known : Sites p events) :
      ∀ e ∈ events, e.pc ∈ (registered os).ordinary p :=
    fun e he => List.mem_append_left _ (known e he)
  have ordinary : ∀ e ∈ publicTrace p, e.pc ∈ (registered os).ordinary p := by
    unfold publicTrace
    by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
    · rw [if_pos short]
      exact wrapper (sizingSites p)
    · rw [if_neg short]
      split
      · exact wrapper (rejectSites p)
      · have enough : 64 ≤ p.signatureCapacity := Nat.le_of_not_gt (fun e => short (Or.inr e))
        exact acceptedTraceAll (fun _ => wrapper)
          (fun e he => List.mem_append_right _ (integerOrdinary h enough (Or.inl rfl) (Or.inl rfl) e he))
          (fun e he => List.mem_append_right _ (integerOrdinary h enough (Or.inr rfl) (Or.inr rfl) e he))
  rw [trace]
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  exact if_pos (ordinary e he)

theorem mappedCallees (reg : RegisteredInteger os) : Results (registered os) (registered os).mappedCalls := by
  intro l g es t h run
  exact (allPublications h reg run).2.2.1

theorem checkedABI (reg : RegisteredInteger os) :
    Results (registered os) fun l s _ t => (registered os).abi l s t := by
  intro l g es t h run
  exact (allPublications h reg run).2.2.2

end Quic.DerSigGet.X86_64
