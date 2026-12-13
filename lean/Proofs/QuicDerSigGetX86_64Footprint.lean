import Proofs.QuicDerSigGetX86_64Obligations

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Quic.DerSigGet.X86_64

open X86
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
    let p := key (os := os) l g.cpu
    DataSafe os.profile p (sizingTrace p) ∧
    (8 ≤ p.foundCapacity → DataSafe os.profile p (rejectTrace p)) ∧
    DataSafe os.profile p (firstCallTrace p) ∧ DataSafe os.profile p (nextGateTrace p) ∧
    DataSafe os.profile p (secondCallTrace p) ∧
    (∀ matched, DataSafe os.profile p (finishTrace p matched)) ∧
    (8 ≤ p.foundCapacity → DataSafe os.profile p (publicationTrace p)) := by
  let p := key (os := os) l g.cpu
  let f := p.sp - 80
  have validBounds : p.boundsRegion.Valid := h.geometry.valid _ (by simp [p])
  have validIn : p.inputRegion.Valid := Quic.DerIntGet.valid_mono h.geometry.declared.1
    (h.geometry.valid (region p.input g.extents.input) (by simp [p]))
  have validFound : p.foundRegion.Valid := Quic.DerIntGet.valid_mono h.geometry.declared.2.1
    (h.geometry.valid (region p.found g.extents.found) (by simp [p]))
  have boundsRead (i : Nat) (fit : i+8 ≤ 24) :
      AllowedRead os.profile p (some (address p.bounds i, 8)) :=
    Or.inr (Or.inl (blockInside validBounds (by omega) fit))
  have inputRead (i : Nat) (fit : i+1 ≤ p.count) :
      AllowedRead os.profile p (some (address p.input i, 1)) :=
    Or.inl (blockInside validIn (by omega) fit)
  have stackRead (i : Nat) (fit : i+8 ≤ 88) :
      AllowedRead os.profile p (some (address f i, 8)) := by
    apply Or.inr
    apply Or.inr
    have safe := blockInside (stackValid h.geometry) (by omega : i < 88) fit
    simpa [Public.stack, stackSizes os, f] using safe
  have stackWrite (i : Nat) (fit : i+8 ≤ 80) :
      AllowedWrite p (some (address f i, 8)) :=
    Or.inr (Or.inr (blockInside (stackWritableValid h.geometry) (by omega) fit))
  have localRead (i : Nat) (fit : 8+i+8 ≤ 88) :
      AllowedRead os.profile p (some (address (frameAddress p) i, 8)) := by
    rw [frameAsStack]
    exact stackRead _ fit
  have localWrite (i : Nat) (fit : 8+i+8 ≤ 80) :
      AllowedWrite p (some (address (frameAddress p) i, 8)) := by
    rw [frameAsStack]
    exact stackWrite _ fit
  have topRead : AllowedRead os.profile p (some (p.sp, 8)) := by
    have top : address f 80 = p.sp := by
      change p.sp - 80#64 + 80#64 = p.sp
      bv_omega
    exact top ▸ stackRead 80 (by decide)
  have callWrite : AllowedWrite p (some (f, 8)) := by
    simpa only [Quic.DerIntGet.address_zero] using stackWrite 0 (by decide)
  have foundWrite (enough : 8 ≤ p.foundCapacity) : AllowedWrite p (some (p.found, 8)) := by
    apply Or.inl
    simpa only [Quic.DerIntGet.address_zero] using
      blockInside validFound (by omega : 0 < p.foundCapacity) (by omega : 0 + 8 ≤ p.foundCapacity)
  have caps : DataSafe os.profile p (capacityTrace p) := by
    unfold capacityTrace
    split <;> intro e he
    all_goals
      simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨trivial, trivial⟩
        | exact ⟨boundsRead 8 (by decide), trivial⟩
        | exact ⟨boundsRead 16 (by decide), trivial⟩
  have saved : DataSafe os.profile p (saveTrace p) := by
    intro e he
    simp [saveTrace] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨trivial, localWrite 40 (by decide)⟩
    · exact ⟨trivial, localWrite 48 (by decide)⟩
    · exact ⟨trivial, localWrite 56 (by decide)⟩
    · exact ⟨by simpa only [Quic.DerIntGet.address_zero] using boundsRead 0 (by decide), trivial⟩
  have count : DataSafe os.profile p (countTrace p) := by
    unfold countTrace
    split <;> intro e he
    all_goals
      simp at he
      rcases he with rfl | rfl | rfl | rfl
      all_goals exact ⟨trivial, trivial⟩
  have head : DataSafe os.profile p (headerTrace p) := by
    unfold headerTrace
    refine dataAppend (dataAppend (dataAppend caps saved) count) ?_
    by_cases reject : p.count < 8 ∨ 72 < p.count
    · simp [reject, DataSafe]
    · rw [if_neg reject]
      have start : 8 ≤ p.count := Nat.le_of_not_gt (fun e => reject (Or.inl e))
      apply dataAppend
      · intro e he
        simp [tagTrace] at he
        rcases he with rfl | rfl
        · exact ⟨by simpa only [Quic.DerIntGet.address_zero] using inputRead 0 (by omega), trivial⟩
        · exact ⟨trivial, trivial⟩
      · split
        · intro e he
          simp [lengthTrace] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨inputRead 1 (by omega), trivial⟩
          all_goals exact ⟨trivial, trivial⟩
        · simp [DataSafe]
  have first : DataSafe os.profile p (firstSetupTrace p) := by
    intro e he
    simp [firstSetupTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, by simpa only [Quic.DerIntGet.address_zero] using localWrite 0 (by decide)⟩
    · exact ⟨trivial, localWrite 8 (by decide)⟩
    · exact ⟨trivial, localWrite 16 (by decide)⟩
    · exact ⟨trivial, localWrite 24 (by decide)⟩
    all_goals exact ⟨trivial, trivial⟩
  have next : DataSafe os.profile p (nextGateTrace p) := by
    intro e he
    simp [nextGateTrace] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨localRead 32 (by decide), trivial⟩
    all_goals exact ⟨trivial, trivial⟩
  have second : DataSafe os.profile p (secondSetupTrace p) := by
    intro e he
    simp [secondSetupTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, localWrite 8 (by decide)⟩
    · exact ⟨localRead 40 (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨localRead 56 (by decide), trivial⟩
    · exact ⟨trivial, trivial⟩
  have final (matched : Bool) : DataSafe os.profile p (finishTrace p matched) := by
    unfold finishTrace
    apply dataAppend
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl
      · exact ⟨localRead 32 (by decide), trivial⟩
      · exact ⟨by simpa only [Quic.DerIntGet.address_zero] using localRead 0 (by decide), trivial⟩
      · exact ⟨trivial, trivial⟩
    · split
      · intro e he
        simp at he
        rcases he with rfl | rfl
        all_goals exact ⟨trivial, trivial⟩
      · exact blank _ _ _
  have publish (enough : 8 ≤ p.foundCapacity) : DataSafe os.profile p (publicationTrace p) := by
    intro e he
    simp [publicationTrace] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨localRead 48 (by decide), trivial⟩
    · exact ⟨trivial, foundWrite enough⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨topRead, trivial⟩
  have call (pc : Address) : DataSafe os.profile p [⟨pc, none, some (f, 8)⟩] := by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨trivial, callWrite⟩
  refine ⟨?_, fun enough => dataAppend (dataAppend head (blank _ _ _)) (publish enough),
    dataAppend (dataAppend head first) (call _), next, dataAppend (dataAppend next second) (call _),
    final, publish⟩
  unfold sizingTrace
  apply dataAppend caps
  intro e he
  simp at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨topRead, trivial⟩

private theorem calleeSafe {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {start slot resume : Nat} (enough : 64 ≤ (key (os := os) l g.cpu).signatureCapacity)
    (slotOK : slot = 0 ∨ slot = 32) (resumeOK : resume = 126 ∨ resume = 168) :
    let p := key (os := os) l g.cpu
    let q := integerPublic p (address p.entry resume) start slot
    ∀ e ∈ Quic.DerIntGet.X86_64.traceX86 q,
      (region p.integerEntry 215).Contains e.pc ∧
      AllowedRead os.profile p e.read ∧ AllowedWrite p e.write := by
  let p := key (os := os) l g.cpu
  let f := p.sp - 80
  let q := integerPublic p (address p.entry resume) start slot
  have geom : Geometry os.profile 210 215 p g.extents := h.geometry
  have callee := integerGeometry (start := start) geom h.stackAligned enough slotOK resumeOK rfl
  have len : os.profile.stack = 8 := stackSizes os
  have stack : p.stack os.profile = region f 88 := by simp [Public.stack, f, len]
  have validStack : (region f 88).Valid := stack ▸ h.geometry.valid _ (by simp [p])
  have validSig : p.signatureRegion.Valid := Quic.DerIntGet.valid_mono geom.declared.2.2
    (h.geometry.valid (region p.signature g.extents.signature) (by simp [p]))
  change 64 ≤ p.signatureCapacity at enough
  have fitsSig : slot + 32 ≤ p.signatureCapacity := by
    rcases slotOK with rfl | rfl <;> omega
  have qBounds : Inside (p.stack os.profile) q.boundsRegion.base q.boundsRegion.size := by
    rw [stack]
    exact blockInside validStack (by decide : 8 < 88) (by decide : 8 + 32 ≤ 88)
  have qStack : Inside (p.stack os.profile) q.stack os.profile.stack := by
    rw [stack, len]
    change f.toNat ≤ f.toNat ∧ f.toNat + 8 ≤ f.toNat + 88
    omega
  have qNext : Inside p.stackWritable q.nextRegion.base q.nextRegion.size :=
    blockInside (stackWritableValid geom) (by decide : 40 < 80) (by decide : 40 + 8 ≤ 80)
  have qMag : Inside p.signatureRegion q.magnitudeRegion.base q.magnitudeRegion.size :=
    blockInside validSig (by omega : slot < p.signatureCapacity) fitsSig
  change ∀ e ∈ Quic.DerIntGet.X86_64.traceX86 q, _ ∧ _ ∧ _
  intro e he
  obtain ⟨⟨i, bound, location⟩, read, write⟩ := Quic.DerIntGet.X86_64.traceSafe callee len e he
  refine ⟨?_, ?_, ?_⟩
  · rw [location]
    exact Quic.DerIntGet.contains_of_index _ callee.codeValid (Quic.DerIntGet.X86_64.offsetWithin i bound)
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
  let p := key (os := os) l g.cpu
  obtain ⟨sameTrace, _⟩ := allPublications h reg run
  obtain ⟨sizing, rejected, first, next, second, final, publish⟩ := wrapperData h
  have textValid : (region p.entry imageX86_64.length).Valid := h.geometry.valid _ (by simp [p])
  change ∀ e ∈ es, ((region p.entry 210).Contains e.pc ∨ (region p.integerEntry 215).Contains e.pc) ∧
    AllowedRead os.profile p e.read ∧ AllowedWrite p e.write
  rw [sameTrace]
  change ∀ e ∈ publicTrace p, _ ∧ _ ∧ _
  have combined {trace : List Access} (sites : Sites p trace) (data : DataSafe os.profile p trace) :
      ∀ e ∈ trace, ((region p.entry 210).Contains e.pc ∨ (region p.integerEntry 215).Contains e.pc) ∧
        AllowedRead os.profile p e.read ∧ AllowedWrite p e.write := by
    intro e he
    obtain ⟨i, mem, eq⟩ := List.mem_map.mp (sites e he)
    have bound := (by decide : ∀ i ∈ offsetsX86_64, i < imageX86_64.length) i mem
    refine ⟨Or.inl ?_, data e he⟩
    rw [← eq]
    exact Quic.DerIntGet.contains_of_index _ textValid bound
  unfold publicTrace
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · rw [if_pos short]
    exact combined (sizingSites p) sizing
  · rw [if_neg short]
    have found : 8 ≤ p.foundCapacity := Nat.le_of_not_gt (fun e => short (Or.inl e))
    have enough : 64 ≤ p.signatureCapacity := Nat.le_of_not_gt (fun e => short (Or.inr e))
    split
    · exact combined (rejectSites p) (rejected found)
    · unfold acceptedTrace
      intro e he
      simp only [List.mem_append] at he
      rcases he with (((a | b) | c) | d)
      · exact combined (firstCallSites p) first e a
      · obtain ⟨loc, data⟩ := calleeSafe h (start := 2) enough (Or.inl rfl) (Or.inl rfl) e b
        exact ⟨Or.inr loc, data⟩
      · split at c
        · exact combined (appendSites (nextGateSites p) (rejectMarkerSites p))
            (dataAppend next (blank _ _ _)) e c
        · simp only [List.mem_append] at c
          rcases c with (a | b) | c
          · exact combined (secondCallSites p) second e a
          · obtain ⟨loc, data⟩ := calleeSafe h enough (Or.inr rfl) (Or.inr rfl) e b
            exact ⟨Or.inr loc, data⟩
          · exact combined (finishSites p _) (final _) e c
      · exact combined (publicationSites p) (publish found) e d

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

end Quic.DerSigGet.X86_64
