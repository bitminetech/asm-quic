import Proofs.QuicDerSigGetARM64Obligations

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address Region)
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

private theorem wrapperData {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) :
    let p := key (os := os) l g.state
    DataSafe os.profile p (sizingTrace p) ∧
    (8 ≤ p.foundCapacity → DataSafe os.profile p (rejectHeaderTrace p)) ∧
    DataSafe os.profile p (headerTrace p ++ firstSetupTrace p ++ nextTrace p ++ secondSetupTrace p) ∧
    (∀ matched, DataSafe os.profile p (finalCheckTrace p matched)) ∧
    (8 ≤ p.foundCapacity → DataSafe os.profile p (publicationTrace p ++ returnTrace p)) := by
  let p := key (os := os) l g.state
  let f := p.sp - 80
  have len : os.profile.stack = 0 := by cases os <;> rfl
  have stack : p.stack os.profile = region f 80 := by simp [Public.stack, f, len]
  have validStack : (region f 80).Valid := stack ▸ h.geometry.valid _ (by simp [p])
  have validBounds : p.boundsRegion.Valid := h.geometry.valid _ (by simp [p])
  have validIn : p.inputRegion.Valid := Quic.DerIntGet.valid_mono h.geometry.declared.1
    (h.geometry.valid (region p.input g.extents.input) (by simp [p]))
  have validFound : p.foundRegion.Valid := Quic.DerIntGet.valid_mono h.geometry.declared.2.1
    (h.geometry.valid (region p.found g.extents.found) (by simp [p]))
  have boundsRead (off width : Nat) (fit : off + width ≤ 24) (start : off < 24) :
      AllowedRead os.profile p (some (address p.bounds off, width)) :=
    Or.inr (Or.inl (blockInside validBounds start fit))
  have inRead (off width : Nat) (fit : off + width ≤ p.count) (start : off < p.count) :
      AllowedRead os.profile p (some (address p.input off, width)) :=
    Or.inl (blockInside validIn start fit)
  have stackRead (off width : Nat) (fit : off + width ≤ 80) (start : off < 80) :
      AllowedRead os.profile p (some (address f off, width)) := by
    change _ ∨ _ ∨ Inside (p.stack os.profile) (address f off) width
    rw [stack]
    exact Or.inr (Or.inr (blockInside validStack start fit))
  have stackWrite (off width : Nat) (fit : off + width ≤ 80) (start : off < 80) :
      AllowedWrite p (some (address f off, width)) :=
    Or.inr (Or.inr (blockInside validStack start fit))
  have baseRead (width : Nat) (fit : width ≤ 80) :
      AllowedRead os.profile p (some (f, width)) := by
    simpa only [Quic.DerIntGet.address_zero] using stackRead 0 width (by omega) (by decide)
  have baseWrite (width : Nat) (fit : width ≤ 80) :
      AllowedWrite p (some (f, width)) := by
    simpa only [Quic.DerIntGet.address_zero] using stackWrite 0 width (by omega) (by decide)
  have foundWrite (enough : 8 ≤ p.foundCapacity) : AllowedWrite p (some (p.found, 8)) := by
    apply Or.inl
    simpa only [Quic.DerIntGet.address_zero] using
      blockInside validFound (by omega : 0 < p.foundCapacity) (by omega : 0 + 8 ≤ p.foundCapacity)
  have stk : DataSafe os.profile p (stackTrace p) := by
    intro e he
    simp [stackTrace] at he
    rcases he with rfl | rfl
    · exact ⟨trivial, baseWrite 16 (by decide)⟩
    · exact ⟨trivial, trivial⟩
  have caps : DataSafe os.profile p (capacityTrace p) := by
    unfold capacityTrace
    apply dataAppend
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl
      · exact ⟨boundsRead 8 8 (by decide) (by decide), trivial⟩
      all_goals exact ⟨trivial, trivial⟩
    · split
      · simp [DataSafe]
      · intro e he
        simp at he
        rcases he with rfl | rfl | rfl
        · exact ⟨boundsRead 16 8 (by decide) (by decide), trivial⟩
        all_goals exact ⟨trivial, trivial⟩
  have args : DataSafe os.profile p (argTrace p) := by
    intro e he
    simp [argTrace] at he
    rcases he with rfl | rfl
    · exact ⟨trivial, stackWrite 56 16 (by decide) (by decide)⟩
    · exact ⟨trivial, stackWrite 72 8 (by decide) (by decide)⟩
  have count : DataSafe os.profile p (countTrace p) := by
    unfold countTrace
    apply dataAppend
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl
      · simpa only [Quic.DerIntGet.address_zero] using
          (And.intro (boundsRead 0 8 (by decide) (by decide)) trivial)
      all_goals exact ⟨trivial, trivial⟩
    · split
      · simp [DataSafe]
      · intro e he
        simp at he
        rcases he with rfl | rfl
        all_goals exact ⟨trivial, trivial⟩
  have head : DataSafe os.profile p (headerTrace p) := by
    unfold headerTrace
    refine dataAppend (dataAppend (dataAppend (dataAppend stk caps) args) count) ?_
    by_cases reject : p.count < 8 ∨ 72 < p.count
    · simp [reject, DataSafe]
    · rw [if_neg reject]
      have start : 8 ≤ p.count := Nat.le_of_not_gt (fun e => reject (Or.inl e))
      apply dataAppend
      · intro e he
        simp [tagTrace] at he
        rcases he with rfl | rfl | rfl
        · simpa only [Quic.DerIntGet.address_zero] using
            (And.intro (inRead 0 1 (by omega) (by omega)) trivial)
        all_goals exact ⟨trivial, trivial⟩
      · split
        · intro e he
          simp [lengthTrace] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨inRead 1 1 (by omega) (by omega), trivial⟩
          all_goals exact ⟨trivial, trivial⟩
        · simp [DataSafe]
  have first : DataSafe os.profile p (firstSetupTrace p) := by
    intro e he
    simp [firstSetupTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, stackWrite 16 16 (by decide) (by decide)⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, stackWrite 32 16 (by decide) (by decide)⟩
    all_goals exact ⟨trivial, trivial⟩
  have next : DataSafe os.profile p (nextTrace p) := by
    intro e he
    simp [nextTrace] at he
    rcases he with rfl | rfl
    · exact ⟨stackRead 48 8 (by decide) (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
  have second : DataSafe os.profile p (secondSetupTrace p) := by
    intro e he
    simp [secondSetupTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, stackWrite 24 8 (by decide) (by decide)⟩
    · exact ⟨stackRead 56 8 (by decide) (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨stackRead 72 8 (by decide) (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
  have final (matched : Bool) : DataSafe os.profile p (finalCheckTrace p matched) := by
    unfold finalCheckTrace
    apply dataAppend
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨stackRead 48 8 (by decide) (by decide), trivial⟩
      · exact ⟨stackRead 16 8 (by decide) (by decide), trivial⟩
      all_goals exact ⟨trivial, trivial⟩
    · split
      · intro e he
        simp at he
        rcases he with rfl | rfl
        all_goals exact ⟨trivial, trivial⟩
      · exact blank _ _ _
  have publish (enough : 8 ≤ p.foundCapacity) :
      DataSafe os.profile p (publicationTrace p ++ returnTrace p) := by
    intro e he
    simp [publicationTrace, returnTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨stackRead 64 8 (by decide) (by decide), trivial⟩
    · exact ⟨trivial, foundWrite enough⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨baseRead 16 (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
  refine ⟨?_, ?_, dataAppend (dataAppend (dataAppend head first) next) second, final, publish⟩
  · unfold sizingTrace
    apply dataAppend (dataAppend stk caps)
    intro e he
    simp at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨baseRead 16 (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
  · intro enough
    unfold rejectHeaderTrace
    rw [List.append_assoc (headerTrace p ++ _) (publicationTrace p)]
    exact dataAppend (dataAppend head (blank _ _ _)) (publish enough)

private theorem calleeSafe {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {start slot resume : Nat} (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (slotOK : slot = 0 ∨ slot = 32) (resumeOK : resume = 120 ∨ resume = 156) :
    let p := key (os := os) l g.state
    let q := integerPublic p (address p.entry resume) start slot
    ∀ e ∈ Quic.DerIntGet.ARM64.traceArm q,
      (region p.integerEntry 256).Contains e.pc ∧
      AllowedRead os.profile p e.read ∧ AllowedWrite p e.write := by
  let p := key (os := os) l g.state
  let f := p.sp - 80
  let q := integerPublic p (address p.entry resume) start slot
  have geom : Geometry os.profile 212 256 p g.extents := h.geometry
  have callee := integerGeometry (start := start) geom h.stackAligned enough slotOK resumeOK rfl
  have len : os.profile.stack = 0 := by cases os <;> rfl
  have stack : p.stack os.profile = region f 80 := by simp [Public.stack, f, len]
  have validStack : (region f 80).Valid := stack ▸ h.geometry.valid _ (by simp [p])
  have validSig : p.signatureRegion.Valid := Quic.DerIntGet.valid_mono geom.declared.2.2
    (h.geometry.valid (region p.signature g.extents.signature) (by simp [p]))
  change 64 ≤ p.signatureCapacity at enough
  have fitsSig : slot + 32 ≤ p.signatureCapacity := by
    rcases slotOK with rfl | rfl <;> omega
  have qBounds : Inside (p.stack os.profile) q.boundsRegion.base q.boundsRegion.size := by
    rw [stack]
    exact blockInside validStack (by decide : 16 < 80) (by decide : 16 + 32 ≤ 80)
  have qStack : Inside (p.stack os.profile) q.stack os.profile.stack := by
    rw [stack, len]
    change f.toNat ≤ f.toNat ∧ f.toNat + 0 ≤ f.toNat + 80
    omega
  have qNext : Inside p.stackWritable q.nextRegion.base q.nextRegion.size :=
    blockInside validStack (by decide : 48 < 80) (by decide : 48 + 8 ≤ 80)
  have qMag : Inside p.signatureRegion q.magnitudeRegion.base q.magnitudeRegion.size :=
    blockInside validSig (by omega : slot < p.signatureCapacity) fitsSig
  change ∀ e ∈ Quic.DerIntGet.ARM64.traceArm q, _ ∧ _ ∧ _
  intro e he
  obtain ⟨⟨i, bound, location⟩, read, write⟩ := Quic.DerIntGet.ARM64.traceSafe callee e he
  refine ⟨?_, ?_, ?_⟩
  · rw [location]
    exact Quic.DerIntGet.contains_of_index _ callee.codeValid (by omega : 4*i < 256)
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

theorem checkedFootprint {os : OS} (reg : RegisteredInteger os) : Footprint (registered os) := by
  intro l g es t h run
  let p := key (os := os) l g.state
  obtain ⟨sameTrace, _⟩ := allPublications h reg.entry reg.first reg.second run
  obtain ⟨sizing, rejected, ordinary, final, publish⟩ := wrapperData h
  change DataSafe os.profile p (headerTrace p ++ firstSetupTrace p ++ nextTrace p ++ secondSetupTrace p) at ordinary
  have textValid : (region p.entry imageARM64.length).Valid := h.geometry.valid _ (by simp [p])
  change ∀ e ∈ es, ((region p.entry 212).Contains e.pc ∨ (region p.integerEntry 256).Contains e.pc) ∧
    AllowedRead os.profile p e.read ∧ AllowedWrite p e.write
  rw [sameTrace]
  change ∀ e ∈ publicTrace p, _ ∧ _ ∧ _
  have position {trace : List Access} (sites : WrapperSites p trace) (e : Access) (he : e ∈ trace) :
      (region p.entry 212).Contains e.pc := by
    obtain ⟨i, hi, _, eq⟩ := sites e he
    rw [eq]
    exact Quic.DerIntGet.contains_of_index _ textValid hi
  have combined {trace : List Access} (sites : WrapperSites p trace) (data : DataSafe os.profile p trace) :
      ∀ e ∈ trace, ((region p.entry 212).Contains e.pc ∨ (region p.integerEntry 256).Contains e.pc) ∧
        AllowedRead os.profile p e.read ∧ AllowedWrite p e.write :=
    fun e eMem => ⟨Or.inl (position sites e eMem), data e eMem⟩
  unfold publicTrace
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · rw [if_pos short]
    exact combined (sizingSites p) sizing
  · rw [if_neg short]
    have found : 8 ≤ p.foundCapacity := Nat.le_of_not_gt (fun e => short (Or.inl e))
    have enough : 64 ≤ p.signatureCapacity := Nat.le_of_not_gt (fun e => short (Or.inr e))
    split
    · exact combined (rejectionSites p) (rejected found)
    · unfold acceptedTrace
      intro e he
      simp only [List.mem_append] at he
      rcases he with (((((has | has) | has) | has) | has) | has) | has
      · exact combined (headerSites p) (fun a ha => ordinary a (by simp only [List.mem_append]; exact .inl (.inl (.inl ha)))) e has
      · exact combined (firstSetupSites p) (fun a ha => ordinary a (by simp only [List.mem_append]; exact .inl (.inl (.inr ha)))) e has
      · exact combined (fixedSite p 116 (by decide) (by decide) _ _) (blank _ _ _) e has
      · obtain ⟨loc, data⟩ := calleeSafe h (start := 2) enough (Or.inl rfl) (Or.inl rfl) e has
        exact ⟨Or.inr loc, data⟩
      · exact combined (nextSites p) (fun a ha => ordinary a (by simp only [List.mem_append]; exact .inl (.inr ha))) e has
      · split at has
        · exact combined (fixedSite p 188 (by decide) (by decide) _ _) (blank _ _ _) e has
        · simp only [List.mem_append] at has
          rcases has with ((has | has) | has) | has
          · exact combined (secondSetupSites p) (fun a ha => ordinary a (by simp only [List.mem_append]; exact .inr ha)) e has
          · exact combined (fixedSite p 152 (by decide) (by decide) _ _) (blank _ _ _) e has
          · obtain ⟨loc, data⟩ := calleeSafe h enough (Or.inr rfl) (Or.inr rfl) e has
            exact ⟨Or.inr loc, data⟩
          · exact combined (finalCheckSites p _) (final _) e has
      · exact combined (publicationSites p) (publish found) e (List.mem_append.mpr has)

theorem completed {os : OS} (reg : RegisteredInteger os) :
    Quic.Baseline.Equal (requirements (registered os)) := by
  have loading : Quic.Put24.Contract.LoadPreserved os.profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have output := checkedOutputs reg
  have rollback := rollbackOnShort reg
  have footprint := checkedFootprint reg
  have bounded := boundedReturns reg
  have trace := exactPublicTrace reg
  have timing := exactTiming reg
  have interact := noInteraction reg
  have mapped := mappedCallees reg
  exact ⟨resultStatus reg, statusCapacity reg, output, outputsIndependent reg, rollback,
    statusCommit reg, footprint, ⟨footprint, interact⟩, ⟨bounded, interact⟩, interact,
    interact, interact, interact, mapped, ⟨loading, checkedABI reg⟩,
    ⟨footprint, interact⟩, interact, bounded, ⟨bounded, interact⟩, output, trace, trace,
    timing, output, timing, interact, ⟨rollback, interact⟩, interact, ⟨mapped, interact⟩⟩

end Quic.DerSigGet.ARM64
