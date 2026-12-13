import Expected.QuicTlsAppendAligned
import Proofs.QuicTlsAppendBaseline

namespace Quic.TlsAppend

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

private theorem prefixSiteBound (p : Profile) (hi : i ∈ prefixSites p) :
    i + 4 ≤ prefixSize p := by
  cases p <;> simp [prefixSites, prefixSize] at hi ⊢ <;> omega

theorem prefixAway (g : AlignedGeometry p k) (hi : i ∈ prefixSites p) :
    atOffset k.entry i ≠ k.resume := by
  have bound := prefixSiteBound p hi
  have valid := g.validReads (wholeCode p k) (by simp [alignedLoans])
  have inCode : i < (wholeCode p k).size := by change i < prefixSize p + imageLength p; omega
  exact fun h => g.resume (h ▸ inside_offset valid inCode)

private theorem prefixSafe (g : AlignedGeometry p k) (he : e ∈ prefixTrace p k) :
    AlignedSafe p k e ∧ PrefixOrdinary p k.entry e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  let code := wholeCode p k
  have bound := prefixSiteBound p hi
  have codeValid := g.validReads code (by simp [code, alignedLoans])
  have codeRoom : i + 4 ≤ code.size := by change i + 4 ≤ prefixSize p + imageLength p; omega
  have descValid := g.validReads (descriptor k) (by simp [alignedLoans])
  refine ⟨⟨by change 0 < 4; decide, within_offset codeValid (show i < code.size by omega) codeRoom, ?_, ?_⟩, i, hi, rfl, rfl⟩
  · intro a w hh
    by_cases hz : i = 0
    · simp only [hz, if_pos, Option.some.injEq, Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact .inr (.inl (within_offset descValid (show 8 < 16 by decide) (show 8 + 8 ≤ 16 by decide)))
    · simp [hz] at hh
  · intro a w hh
    cases hh

private theorem withinTransfer {r s : Region}
    (lo : s.base.toNat ≤ r.base.toNat)
    (hi : r.base.toNat + r.size ≤ s.base.toNat + s.size)
    (h : Within r a w) : Within s a w := by
  unfold Within at h ⊢
  omega

private theorem suffixSafe (g : AlignedGeometry p k) (h : Safe p (suffixKey p k) e) :
    AlignedSafe p k e := by
  have codeValid := g.validReads (wholeCode p k) (by simp [alignedLoans])
  have codeRoom : prefixSize p < (wholeCode p k).size := by
    change prefixSize p < prefixSize p + imageLength p
    cases p <;> decide
  have code := offset_nat codeValid codeRoom
  have cursor : k.src.toNat = (window k).base.toNat + k.sourceOffset := by
    rw [g.cursor]
    simp only [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat]
    have width : k.sourceOffset < 2^64 := by have := g.cursorNoWrap; omega
    rw [Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt g.cursorNoWrap]
  refine ⟨h.1, ?_, ?_, h.2.2.2⟩
  · apply withinTransfer (h := h.2.1)
    · change k.entry.toNat ≤ (atOffset k.entry (prefixSize p)).toNat
      rw [code]; omega
    · change (atOffset k.entry (prefixSize p)).toNat + imageLength p ≤ _
      rw [code]; simp [wholeCode, Nat.add_assoc]
  · intro a w seen
    rcases h.2.2.1 a w seen with count | desc | src | sp
    · exact .inl count
    · exact .inr (.inl (withinTransfer (r := lengthRegion (suffixKey p k)) (s := descriptor k) (Nat.le_refl _) (by simp [lengthRegion, descriptor, suffixKey]) desc))
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      apply withinTransfer (h := src)
      · change (window k).base.toNat ≤ k.src.toNat
        rw [cursor]; omega
      · change k.src.toNat + (k.extent - k.sourceOffset) ≤ (window k).base.toNat + k.extent
        rw [cursor]
        have fit := g.extentFits
        omega
    · exact .inr (.inr (.inr sp))

theorem alignedEqual {p : Profile} (body : Model p) (headImage)
    (admit : Load p → body.State → Prop) (key : Load p → body.State → Public)
    (run : Load p → body.State → List Access → body.State → Prop)
    (old : Equal (requirements body))
    (safety : body.permitsAccess = Safe p)
    (bound : body.stepsBound = workBound p)
    (geom : ∀ l s, admit l s → AlignedGeometry p (key l s) ∧ AlignedBorrowed p (key l s) (body.outside s))
    (extendRun : ∀ l s, admit l s → ∃ sub mid,
      body.entry sub mid ∧
      ∀ tail t, body.run sub mid tail t → run l s (prefixTrace p (key l s) ++ tail) t)
    (splitRun : ∀ l s es t, admit l s → run l s es t → ∃ sub mid tail,
      sub.actualEntry = atOffset l.actualEntry (prefixSize p) ∧
      body.entry sub mid ∧ body.key sub mid = suffixKey p (key l s) ∧
      body.run sub mid tail t ∧ es = prefixTrace p (key l s) ++ tail ∧
      (key l s).entry = l.actualEntry ∧
      body.byte mid = body.byte s ∧
      (body.frame mid t → body.frame s t) ∧ (body.abi sub mid t → body.abi l s t)) :
    Equal (requirements (alignedModel body headImage admit key run)) := by
  let m := alignedModel body headImage admit key run
  have loading : Quic.Put24.Contract.LoadPreserved p := by
    intro l
    rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
    bv_omega
  apply completed m loading
  · intro l s hs
    obtain ⟨sub, mid, h, liftRun⟩ := extendRun l s hs
    obtain ⟨es, t, hr⟩ := old.terminationAndBounds.1 sub mid h
    exact ⟨prefixTrace p (key l s) ++ es, t, liftRun es t hr⟩
  · intro l s es t hs hr
    obtain ⟨sub, mid, tail, loc, hmid, hk, hrun, he, entry, bytes, frame, abi⟩ := splitRun l s es t hs hr
    have g := geom l s hs
    have scope := old.memoryBounds sub mid tail t hmid hrun
    have outcome := old.permittedDisclosure sub mid tail t hmid hrun
    have d : Disclosure m (key l s) s t := by
      obtain ⟨status, output, core, mem⟩ := outcome
      rw [hk] at status output mem
      refine ⟨?_, ?_, frame core, ?_⟩
      · unfold StatusAgrees result at status ⊢
        simpa [m, alignedModel, suffixKey, bytes] using status
      · unfold OutputAgrees result at output ⊢
        simpa [m, alignedModel, suffixKey, bytes] using output
      · simpa [m, alignedModel, suffixKey, bytes] using mem
    have roll : Rollback m s t := by
      have h := old.rollback sub mid tail t hmid hrun
      simpa [Rollback, m, alignedModel, bytes] using h
    have copy := old.priorContentsIndependent sub mid tail t hmid hrun
    dsimp only at copy
    rw [hk] at copy
    have safe : ∀ e ∈ es, m.permitsAccess (key l s) e := by
      intro e member
      rw [he, List.mem_append] at member
      rcases member with pre | post
      · exact (prefixSafe g.1 pre).1
      · have h := scope.2.2 e post
        rw [safety, hk] at h
        exact suffixSafe g.1 h
    have size := old.terminationAndBounds.2 sub mid tail t hmid hrun
    dsimp only at size
    rw [bound, hk] at size
    have steps : es.length ≤ m.stepsBound (key l s).count := by
      simpa [m, alignedModel, he, prefixTrace] using Nat.add_le_add_left size (prefixSites p).length
    have ordinary : ∀ e ∈ es, m.ordinary l.actualEntry e := by
      intro e member
      rw [he, List.mem_append] at member
      rcases member with pre | post
      · exact .inl (entry ▸ (prefixSafe g.1 pre).2)
      · exact .inr (loc ▸ old.interactionReference sub mid tail t hmid hrun e post)
    exact ⟨d, roll, by simpa [m, alignedModel, suffixKey, bytes] using copy,
      abi (old.callingConvention.2 sub mid tail t hmid hrun), g.2, safe, steps, ordinary⟩
  · intro l l' s s' es es' t t' hs hs' hr hr' hk
    obtain ⟨sub, mid, tail, _, hmid, midKey, hrun, he, _⟩ := splitRun l s es t hs hr
    obtain ⟨sub', mid', tail', _, hmid', midKey', hrun', he', _⟩ := splitRun l' s' es' t' hs' hr'
    change key l s = key l' s' at hk
    have same : body.key sub mid = body.key sub' mid' := by rw [midKey, midKey', hk]
    have tails := old.publicControlAndAddresses sub sub' mid mid' tail tail' t t' hmid hmid' hrun hrun' same
    rw [he, he', hk, tails]

end Quic.TlsAppend
