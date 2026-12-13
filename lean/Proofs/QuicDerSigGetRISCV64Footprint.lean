import Proofs.QuicDerSigGetRISCV64Obligations

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Quic.DerSigGet.RISCV64

open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.DerIntGet (Access Inside address region)
open Quic.Put24.Contract (Load Profile)

def DataSafe (profile : Profile) (p : Public) (es : List Access) : Prop :=
  ∀ e ∈ es, AllowedRead profile p e.read ∧ AllowedWrite p e.write

private theorem dataAppend {profile : Profile} {p : Public} {es fs : List Access}
    (left : DataSafe profile p es) (right : DataSafe profile p fs) :
    DataSafe profile p (es ++ fs) :=
  fun e h => (List.mem_append.mp h).elim (left e) (right e)

private theorem blank (profile : Profile) (p : Public) (pc : Address) :
    DataSafe profile p [⟨pc, none, none⟩] := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨trivial, trivial⟩

private theorem blockInside {a : Address} {len i n : Nat}
    (valid : (region a len).Valid) (starts : i < len) (bounded : i + n ≤ len) :
    Inside (region a len) (address a i) n := by
  have anchor := Quic.DerIntGet.add_toNat a valid starts
  change a.toNat ≤ (address a i).toNat ∧ (address a i).toNat + n ≤ a.toNat + len
  omega

private theorem stretchInside {r R : Region} {a : Address} {n : Nat}
    (known : Inside r a n) (small : Inside R r.base r.size) : Inside R a n := by
  unfold Inside at *
  omega

private theorem wrapperData {l g} (h : Loaded l g) :
    let p := key l g
    DataSafe .linuxRV p (sizingTrace p) ∧
    (8 ≤ p.foundCapacity → DataSafe .linuxRV p (fullRejectTrace p)) ∧
    DataSafe .linuxRV p (firstCallTrace p) ∧ DataSafe .linuxRV p (nextTrace p) ∧
    DataSafe .linuxRV p (secondCallTrace p) ∧
    (8 ≤ p.foundCapacity → DataSafe .linuxRV p (rejectTrace p)) ∧
    (∀ last, 8 ≤ p.foundCapacity → DataSafe .linuxRV p (finishTrace p last)) := by
  let p := key l g
  have validBounds : p.boundsRegion.Valid := h.geometry.valid _ (by simp [p])
  have validIn : p.inputRegion.Valid := Quic.DerIntGet.valid_mono h.geometry.declared.1
    (h.geometry.valid (region p.input g.extents.input) (by simp [p]))
  have validFound : p.foundRegion.Valid := Quic.DerIntGet.valid_mono h.geometry.declared.2.1
    (h.geometry.valid (region p.found g.extents.found) (by simp [p]))
  have boundsRead (i : Nat) (fit : i + 8 ≤ 24) :
      AllowedRead .linuxRV p (some (address p.bounds i, 8)) :=
    Or.inr (Or.inl (blockInside validBounds (by omega) fit))
  have countRead : AllowedRead .linuxRV p (some (p.bounds, 8)) := by
    simpa only [Quic.DerIntGet.address_zero] using boundsRead 0 (by decide)
  have inputRead (i : Nat) (fit : i + 1 ≤ p.count) :
      AllowedRead .linuxRV p (some (address p.input i, 1)) :=
    Or.inl (blockInside validIn (by omega) fit)
  have stackSafe (i : Nat) (fit : i < 10) :
      Inside p.stackWritable (stackSlot p i) 8 :=
    blockInside (stackValid h.geometry) (by omega : 8 * i < 80) (by omega : 8 * i + 8 ≤ 80)
  have stackRead (i : Nat) (fit : i < 10) :
      AllowedRead .linuxRV p (some (stackSlot p i, 8)) := Or.inr (Or.inr (stackSafe i fit))
  have stackWrite (i : Nat) (fit : i < 10) :
      AllowedWrite p (some (stackSlot p i, 8)) := Or.inr (Or.inr (stackSafe i fit))
  have foundWrite (enough : 8 ≤ p.foundCapacity) : AllowedWrite p (some (p.found, 8)) := by
    apply Or.inl
    simpa only [Quic.DerIntGet.address_zero] using
      blockInside validFound (by omega : 0 < p.foundCapacity) (by omega : 0 + 8 ≤ p.foundCapacity)
  have caps : DataSafe .linuxRV p (capacityTrace p) := by
    unfold capacityTrace
    split <;> intro e he
    · simp [prologueTrace] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨trivial, trivial⟩
        | exact ⟨trivial, stackWrite 8 (by decide)⟩
        | exact ⟨boundsRead 8 (by decide), trivial⟩
    · simp [prologueTrace] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨trivial, trivial⟩
        | exact ⟨trivial, stackWrite 8 (by decide)⟩
        | exact ⟨boundsRead 8 (by decide), trivial⟩
        | exact ⟨boundsRead 16 (by decide), trivial⟩
  have saved : DataSafe .linuxRV p (saveArgsTrace p) := by
    intro e he
    simp [saveArgsTrace] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨trivial, stackWrite 5 (by decide)⟩
    · exact ⟨trivial, stackWrite 6 (by decide)⟩
    · exact ⟨trivial, stackWrite 7 (by decide)⟩
  have count : DataSafe .linuxRV p (countTrace p) := by
    unfold countTrace
    split <;> intro e he
    · simp at he
      rcases he with rfl | rfl | rfl
      all_goals first | exact ⟨trivial, trivial⟩ | exact ⟨countRead, trivial⟩
    · simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ⟨trivial, trivial⟩ | exact ⟨countRead, trivial⟩
  have head : DataSafe .linuxRV p (headerTrace p) := by
    unfold headerTrace
    refine dataAppend (dataAppend (dataAppend caps saved) count) ?_
    by_cases bad : badCount p
    · simp [bad, DataSafe]
    · rw [if_neg bad]
      have start : 8 ≤ p.count := Nat.le_of_not_gt (fun e => bad (Or.inl e))
      unfold sequenceTrace
      apply dataAppend
      · intro e he
        simp [tagTrace] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨by simpa only [Quic.DerIntGet.address_zero] using inputRead 0 (by omega), trivial⟩
        all_goals exact ⟨trivial, trivial⟩
      · split
        · intro e he
          simp [lengthTrace] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨inputRead 1 (by omega), trivial⟩
          all_goals exact ⟨trivial, trivial⟩
        · simp [DataSafe]
  have first : DataSafe .linuxRV p (firstSetupTrace p) := by
    intro e he
    simp [firstSetupTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨trivial, trivial⟩
      | exact ⟨trivial, stackWrite 0 (by decide)⟩
      | exact ⟨trivial, stackWrite 1 (by decide)⟩
      | exact ⟨trivial, stackWrite 2 (by decide)⟩
      | exact ⟨trivial, stackWrite 3 (by decide)⟩
  have next : DataSafe .linuxRV p (nextTrace p) := by
    intro e he
    simp [nextTrace] at he
    rcases he with rfl | rfl
    · exact ⟨stackRead 4 (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
  have second : DataSafe .linuxRV p (secondSetupTrace p) := by
    intro e he
    simp [secondSetupTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, stackWrite 1 (by decide)⟩
    · exact ⟨stackRead 5 (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨stackRead 7 (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
  have returned : DataSafe .linuxRV p (returnTrace p) := by
    intro e he
    simp [returnTrace] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨stackRead 8 (by decide), trivial⟩
    all_goals exact ⟨trivial, trivial⟩
  have published (enough : 8 ≤ p.foundCapacity) : DataSafe .linuxRV p (publicationTrace p) := by
    apply dataAppend _ returned
    intro e he
    simp at he
    rcases he with rfl | rfl | rfl
    · exact ⟨stackRead 6 (by decide), trivial⟩
    · exact ⟨trivial, foundWrite enough⟩
    · exact ⟨trivial, trivial⟩
  have rejected (enough : 8 ≤ p.foundCapacity) : DataSafe .linuxRV p (rejectTrace p) :=
    dataAppend (blank _ _ _) (published enough)
  have final (last : Nat) (enough : 8 ≤ p.foundCapacity) : DataSafe .linuxRV p (finishTrace p last) := by
    unfold finishTrace
    apply dataAppend
    · intro e he
      simp [endTrace] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨stackRead 4 (by decide), trivial⟩
      · exact ⟨stackRead 0 (by decide), trivial⟩
      · exact ⟨trivial, trivial⟩
    · split
      · apply dataAppend _ (published enough)
        intro e he
        simp at he
        rcases he with rfl | rfl <;> exact ⟨trivial, trivial⟩
      · exact rejected enough
  refine ⟨?_, fun enough => dataAppend head (rejected enough),
    dataAppend (dataAppend head first) (blank _ _ _), next,
    dataAppend (dataAppend next second) (blank _ _ _), rejected, final⟩
  exact dataAppend (dataAppend caps (dataAppend (blank _ _ _) (blank _ _ _))) returned

private theorem calleeSafe {l : Load .linuxRV} {g : Invocation} (h : Loaded l g)
    {start slot resume : Nat} (enough : 64 ≤ (key l g).signatureCapacity)
    (slotOK : slot = 0 ∨ slot = 32) (resumeOK : resume = 128 ∨ resume = 164) :
    let p := key l g
    let q := integerPublic p (address p.entry resume) start slot
    ∀ e ∈ Quic.DerIntGet.RISCV64.traceRV q,
      (region p.integerEntry 244).Contains e.pc ∧
      AllowedRead Profile.linuxRV p e.read ∧ AllowedWrite p e.write := by
  let p := key l g
  let f := p.sp - 80
  let q := integerPublic p (address p.entry resume) start slot
  have geom : Geometry Profile.linuxRV 220 244 p g.extents := h.geometry
  have callee := integerGeometry (start := start) geom h.stackAligned enough slotOK resumeOK rfl
  have len : Profile.linuxRV.stack = 0 := rfl
  have stack : p.stack Profile.linuxRV = region f 80 := by simp [Public.stack, f, len]
  have validStack : (region f 80).Valid := stack ▸ h.geometry.valid _ (by simp [p])
  have validSig : p.signatureRegion.Valid := Quic.DerIntGet.valid_mono geom.declared.2.2
    (h.geometry.valid (region p.signature g.extents.signature) (by simp [p]))
  change 64 ≤ p.signatureCapacity at enough
  have fitsSig : slot + 32 ≤ p.signatureCapacity := by
    rcases slotOK with rfl | rfl <;> omega
  have qBounds : Inside (p.stack Profile.linuxRV) q.boundsRegion.base q.boundsRegion.size := by
    rw [stack]
    simpa only [Quic.DerIntGet.address_zero] using blockInside validStack (by decide : 0 < 80) (by decide : 0 + 32 ≤ 80)
  have qStack : Inside (p.stack Profile.linuxRV) q.stack Profile.linuxRV.stack := by
    rw [stack, len]
    change f.toNat ≤ f.toNat ∧ f.toNat + 0 ≤ f.toNat + 80
    omega
  have qNext : Inside p.stackWritable q.nextRegion.base q.nextRegion.size :=
    blockInside (stackValid geom) (by decide : 32 < 80) (by decide : 32 + 8 ≤ 80)
  have qMag : Inside p.signatureRegion q.magnitudeRegion.base q.magnitudeRegion.size :=
    blockInside validSig (by omega : slot < p.signatureCapacity) fitsSig
  change ∀ e ∈ Quic.DerIntGet.RISCV64.traceRV q, _ ∧ _ ∧ _
  intro e he
  obtain ⟨⟨i, bound, location⟩, read, write⟩ := Quic.DerIntGet.RISCV64.traceSafe callee e he
  refine ⟨?_, ?_, ?_⟩
  · rw [location]
    exact Quic.DerIntGet.contains_of_index _ callee.codeValid (Quic.DerIntGet.RISCV64.siteBound bound)
  · cases r : e.read with
    | none => trivial
    | some pair =>
      obtain ⟨a,w⟩ := pair
      rw [r] at read
      rcases read with input | bounds | stack'
      · exact Or.inl input
      · exact Or.inr (Or.inr (stretchInside bounds qBounds))
      · exact Or.inr (Or.inr (stretchInside stack' qStack))
  · cases w : e.write with
    | none => trivial
    | some pair =>
      obtain ⟨a,n⟩ := pair
      rw [w] at write
      rcases write with next | scalar
      · exact Or.inr (Or.inr (stretchInside next qNext))
      · exact Or.inr (Or.inl (stretchInside scalar qMag))

theorem checkedFootprint (registration : RegisteredInteger) : Footprint registered := by
  intro l g es t h run
  let p := key l g
  obtain ⟨sameTrace, _⟩ := allPublications h registration run
  obtain ⟨sizing, rejected, first, next, second, rejection, final⟩ := wrapperData h
  have textValid : (region p.entry imageRISCV64.length).Valid := h.geometry.valid _ (by simp [p])
  change ∀ e ∈ es, ((region p.entry 220).Contains e.pc ∨ (region p.integerEntry 244).Contains e.pc) ∧
    AllowedRead Profile.linuxRV p e.read ∧ AllowedWrite p e.write
  rw [sameTrace]
  change ∀ e ∈ publicTrace p, _ ∧ _ ∧ _
  have combined {trace : List Access} (sites : Sites p trace) (data : DataSafe Profile.linuxRV p trace) :
      ∀ e ∈ trace, ((region p.entry 220).Contains e.pc ∨ (region p.integerEntry 244).Contains e.pc) ∧
        AllowedRead Profile.linuxRV p e.read ∧ AllowedWrite p e.write := by
    intro e he
    obtain ⟨i, mem, eq⟩ := List.mem_map.mp (sites e he)
    have bound := (by decide : ∀ i ∈ offsetsRISCV64, i < imageRISCV64.length) i mem
    refine ⟨Or.inl ?_, data e he⟩
    rw [← eq]
    exact Quic.DerIntGet.contains_of_index _ textValid bound
  unfold publicTrace
  by_cases small : short p
  · rw [if_pos small]
    exact combined (sizingSites p) sizing
  · rw [if_neg small]
    have found : 8 ≤ p.foundCapacity := Nat.le_of_not_gt (fun e => small (Or.inl e))
    have enough : 64 ≤ p.signatureCapacity := Nat.le_of_not_gt (fun e => small (Or.inr e))
    split
    · exact combined (appendSites (headerSites p) (rejectSites p)) (rejected found)
    · unfold acceptedTrace
      intro e he
      simp only [List.mem_append] at he
      rcases he with (a | b) | rest
      · exact combined (firstCallSites p) first e a
      · obtain ⟨loc, data⟩ := calleeSafe h (start := 2) enough (Or.inl rfl) (Or.inl rfl) e b
        exact ⟨Or.inr loc, data⟩
      · split at rest
        · exact combined (appendSites (nextSites p) (rejectSites p))
            (dataAppend next (rejection found)) e rest
        · simp only [List.mem_append] at rest
          rcases rest with (a | b) | c
          · exact combined (secondCallSites p) second e a
          · obtain ⟨loc, data⟩ := calleeSafe h enough (Or.inr rfl) (Or.inr rfl) e b
            exact ⟨Or.inr loc, data⟩
          · exact combined (finishSites p _) (final _ found) e c

theorem completed (registration : RegisteredInteger) :
    Quic.Baseline.Equal (requirements registered) := by
  have loading : Quic.Put24.Contract.LoadPreserved Profile.linuxRV := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have output := checkedOutputs registration
  have rollback := rollbackOnShort registration
  have footprint := checkedFootprint registration
  have bounded := boundedReturns registration
  have trace := exactPublicTrace registration
  have timing := exactTiming registration
  have interact := noInteraction registration
  have mapped := mappedCallees registration
  exact ⟨resultStatus registration, statusCapacity registration, output, outputsIndependent registration, rollback,
    statusCommit registration, footprint, ⟨footprint, interact⟩, ⟨bounded, interact⟩, interact,
    interact, interact, interact, mapped, ⟨loading, checkedABI registration⟩,
    ⟨footprint, interact⟩, interact, bounded, ⟨bounded, interact⟩, output, trace, trace,
    timing, output, timing, interact, ⟨rollback, interact⟩, interact, ⟨mapped, interact⟩⟩

end Quic.DerSigGet.RISCV64
