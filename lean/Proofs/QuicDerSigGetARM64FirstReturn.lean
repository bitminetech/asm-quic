import Proofs.QuicDerSigGetARM64Publication

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address callReturn region)
open Quic.DerIntGet.ARM64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem integerNoEarlier {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {start slot resume : Nat}
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (slotOK : slot = 0 ∨ slot = 32) (resumeOK : resume = 120 ∨ resume = 156) :
    let p := key (os := os) l g.state
    ∀ e ∈ Quic.DerIntGet.ARM64.traceArm (integerPublic p (address p.entry resume) start slot),
      e.pc ≠ callReturn l := by
  let p := key (os := os) l g.state
  have geom : Geometry os.profile 212 256 p g.extents := h.geometry
  have callee := integerGeometry (start := start) geom h.stackAligned enough slotOK resumeOK rfl
  dsimp only
  intro e he eq
  have location := (Quic.DerIntGet.ARM64.traceSafe callee e he).1
  obtain ⟨i, bound, atSite⟩ := location
  apply h.geometry.returnOutside.2
  change (region p.integerEntry 256).Contains (callReturn l)
  rw [← eq, atSite]
  exact Quic.DerIntGet.contains_of_index _ callee.codeValid (by omega : 4*i < 256)

theorem acceptedTraceAll {p : Public} {P : Access → Prop}
    (wrapper : ∀ es, WrapperSites p es → ∀ e ∈ es, P e)
    (first : ∀ e ∈ Quic.DerIntGet.ARM64.traceArm (integerPublic p (address p.entry 120) 2 0), P e)
    (second : ∀ e ∈ Quic.DerIntGet.ARM64.traceArm
      (integerPublic p (address p.entry 156) (integerNext p 2) 32), P e) :
    ∀ e ∈ acceptedTrace p, P e := by
  unfold acceptedTrace
  intro e he
  have place {es} (accepted : WrapperSites p es) (he : e ∈ es) : P e := wrapper es accepted e he
  simp only [List.mem_append] at he
  rcases he with (((((has | has) | has) | has) | has) | has) | has
  · exact place (headerSites p) has
  · exact place (firstSetupSites p) has
  · exact place (fixedSite p 116 (by decide) (by decide) _ _) has
  · exact first e has
  · exact place (nextSites p) has
  · split at has
    · exact place (fixedSite p 188 (by decide) (by decide) _ _) has
    · simp only [List.mem_append] at has
      rcases has with ((has | has) | has) | has
      · exact place (secondSetupSites p) has
      · exact place (fixedSite p 152 (by decide) (by decide) _ _) has
      · exact second e has
      · exact place (finalCheckSites p _) has
  · exact place (publicationSites p) (List.mem_append.mpr has)
theorem acceptedFirstReturn {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity) :
    ∀ e ∈ acceptedTrace (key (os := os) l g.state), e.pc ≠ callReturn l :=
  acceptedTraceAll (fun _ => wrapperNoEarlier h)
    (integerNoEarlier h enough (Or.inl rfl) (Or.inl rfl))
    (integerNoEarlier h enough (Or.inr rfl) (Or.inr rfl))

theorem rejectedFormula {p : Public} (count : p.bytes.length = p.count)
    (invalid : (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p) :
    read p.bytes = ⟨false, none, none⟩ := by
  rw [← integer_results]
  unfold fromIntegerResults
  by_cases badSize : p.count < 8 ∨ 72 < p.count
  · have bad : p.bytes.length < 8 ∨ 72 < p.bytes.length := by rwa [count]
    rw [if_pos bad]
  · have within : ¬(p.bytes.length < 8 ∨ 72 < p.bytes.length) := by rwa [count]
    have bad : p.bytes[0]? ≠ some 48 ∨ (p.bytes[1]?.getD 0).toNat ≠ p.bytes.length - 2 := by
      by_cases tag : p.bytes[0]? = some 48
      · apply Or.inr
        intro len
        apply invalid.resolve_left badSize
        refine ⟨?_, ?_⟩
        · rw [tag]
          decide
        · rw [← count]
          exact len
      · exact Or.inl tag
    rw [if_neg within, if_pos bad]

theorem rejectFirstReturn {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) :
    ∀ e ∈ rejectHeaderTrace (key (os := os) l g.state), e.pc ≠ callReturn l :=
  wrapperNoEarlier h (rejectionSites _)

def publicTrace (p : Public) : List Access :=
  if p.foundCapacity < 8 ∨ p.signatureCapacity < 64 then sizingTrace p
  else if (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p then rejectHeaderTrace p
  else acceptedTrace p

def Publication (p : Public) (before : Memory) (t : State) : Prop :=
  if p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  then t.readReg64 .x0 = 1 ∧ t.pc = p.continuation ∧ t.sp = p.sp ∧ t.status = .Running ∧
      ByteFrame p.stackWritable.Contains before t.mem
  else PublishedResult p t ∧ ByteFrame (PublicationWrites p) before t.mem

theorem publicationWitness {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registeredEntry : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile)
    (firstRegistered : address (linkedEntry os.profile) 116 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (secondRegistered : address (linkedEntry os.profile) 152 ∈ Quic.DerIntGet.linkedCalls os.profile) :
    let p := key (os := os) l g.state
    ∃ t, (registered os).run l g (publicTrace p) t ∧ Publication p g.state.mem t.state ∧ (registered os).mappedCalls l g (publicTrace p) t ∧ Frame g.state t.state := by
  let p := key (os := os) l g.state
  change ∃ t, (registered os).run l g (publicTrace p) t ∧ Publication p g.state.mem t.state ∧ (registered os).mappedCalls l g (publicTrace p) t ∧ Frame g.state t.state
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · obtain ⟨t, run, mapped, status, sp, live, abi, frame⟩ := sizingFailure h short
    refine ⟨t, ?_, ?_, ?_, abi⟩
    · simpa only [publicTrace, if_pos short] using run
    · simpa only [Publication, if_pos short] using
        (show t.state.readReg64 .x0 = 1 ∧ t.state.pc = p.continuation ∧
          t.state.sp = p.sp ∧ t.state.status = .Running ∧
          ByteFrame p.stackWritable.Contains g.state.mem t.state.mem from ⟨status, run.2.1, sp, live, frame⟩)
    · simpa only [publicTrace, if_pos short] using mapped
  · have f : 8 ≤ p.foundCapacity := Nat.le_of_not_gt (fun e => short (Or.inl e))
    have s : 64 ≤ p.signatureCapacity := Nat.le_of_not_gt (fun e => short (Or.inr e))
    by_cases invalid : (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p
    · obtain ⟨t, exec, pc, sp, live, status, found, abi, frame⟩ := rejectHeader h f s invalid
      have readback := rejectedFormula h.geometry.captured invalid
      have output : PublishedResult p t := by
        refine ⟨pc, sp, live, status, ?_, ?_, ?_⟩
        · rw [readback]
          exact found
        · intro r absent
          rw [readback] at absent
          contradiction
        · intro s absent
          rw [readback] at absent
          contradiction
      refine ⟨⟨t, g.extents⟩, ?_, ?_, ?_, abi⟩
      · rw [publicTrace, if_neg short, if_pos invalid]
        exact ⟨exec.1, pc, rejectFirstReturn h, rfl⟩
      · have preserved := frame.mono (Q := PublicationWrites p) (fun _ allowed => allowed.imp id Or.inl)
        simpa only [Publication, if_neg short] using And.intro output preserved
      · rw [publicTrace, if_neg short, if_pos invalid]
        exact Or.inl (wrapperRunOfSites h exec (rejectionSites p))
    · have bounded : 8 ≤ p.count ∧ p.count ≤ 72 :=
        ⟨Nat.le_of_not_gt (fun e => invalid (Or.inl (Or.inl e))),
         Nat.le_of_not_gt (fun e => invalid (Or.inl (Or.inr e)))⟩
      have header : sequencePassed p := Classical.byContradiction (fun e => invalid (Or.inr e))
      obtain ⟨t, exec, output, frame, mapped, abi⟩ :=
        executePublishedHeader h registeredEntry firstRegistered secondRegistered f s bounded header
      refine ⟨⟨t, g.extents⟩, ?_, ?_, ?_, abi⟩
      · rw [publicTrace, if_neg short, if_neg invalid]
        exact ⟨exec.1, output.pc, acceptedFirstReturn h s, rfl⟩
      · simpa only [Publication, if_neg short] using And.intro output frame
      · simpa only [publicTrace, if_neg short, if_neg invalid] using mapped

theorem allPublications {os : OS} {l : Load os.profile} {g t : Invocation} {es : List Access}
    (h : Loaded os l g)
    (registeredEntry : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile)
    (firstRegistered : address (linkedEntry os.profile) 116 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (secondRegistered : address (linkedEntry os.profile) 152 ∈ Quic.DerIntGet.linkedCalls os.profile)
    (run : (registered os).run l g es t) :
    let p := key (os := os) l g.state
    es = publicTrace p ∧ Publication p g.state.mem t.state := by
  obtain ⟨u, witness, spec, _, _⟩ := publicationWitness h registeredEntry firstRegistered secondRegistered
  have ⟨sameTrace, sameState⟩ := unique run.1 witness.1 run.2.1 witness.2.1 run.2.2.1 witness.2.2.1
  exact ⟨sameTrace, sameState.symm ▸ spec⟩

end Quic.DerSigGet.ARM64
