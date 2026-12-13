import Proofs.QuicDerSigGetX86_64Publication
import Proofs.QuicDerSigGetX86_64Sizing

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero callReturn region)
open Quic.DerIntGet.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem sizingSites (p : Public) : Sites p (sizingTrace p) := by
  apply appendSites (capacitySites p)
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals exact List.mem_map.mpr ⟨_, by decide, rfl⟩

theorem firstCallSites (p : Public) : Sites p (firstCallTrace p) :=
  appendSites (appendSites (headerSites p) (firstSetupSites p))
    (atSite p (by decide : 121 ∈ offsetsX86_64) none (some (p.sp - 80, 8)))

theorem secondCallSites (p : Public) : Sites p (secondCallTrace p) :=
  appendSites (appendSites (nextGateSites p) (secondSetupSites p))
    (atSite p (by decide : 163 ∈ offsetsX86_64) none (some (p.sp - 80, 8)))

theorem rejectSites (p : Public) : Sites p (rejectTrace p) :=
  appendSites (appendSites (headerSites p) (rejectMarkerSites p)) (publicationSites p)

theorem acceptedTraceAll {p : Public} {P : Access → Prop}
    (wrapper : ∀ es, Sites p es → ∀ e ∈ es, P e)
    (first : ∀ e ∈ firstIntegerTrace p, P e)
    (second : ∀ e ∈ secondIntegerTrace p (integerNext p 2), P e) :
    ∀ e ∈ acceptedTrace p, P e := by
  intro e he
  unfold acceptedTrace at he
  simp only [List.mem_append] at he
  rcases he with (((a | b) | c) | d)
  · exact wrapper _ (firstCallSites p) e a
  · exact first e b
  · split at c
    · exact wrapper _ (appendSites (nextGateSites p) (rejectMarkerSites p)) e c
    · simp only [List.mem_append] at c
      rcases c with (a | b) | c
      · exact wrapper _ (secondCallSites p) e a
      · exact second e b
      · exact wrapper _ (finishSites p _) e c
  · exact wrapper _ (publicationSites p) e d

theorem wrapperNoEarlier {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {es : List Access} (sites : Sites (key (os := os) l g.cpu) es) :
    ∀ e ∈ es, e.pc ≠ callReturn l := by
  let p := key (os := os) l g.cpu
  intro e he eq
  obtain ⟨i, mem, addr⟩ := List.mem_map.mp (sites e he)
  have bound := (by decide : ∀ i ∈ offsetsX86_64, i < imageX86_64.length) i mem
  have valid := h.geometry.valid (region p.entry imageX86_64.length) (by simp [p])
  exact h.geometry.returnOutside.1 (by
    change (region p.entry imageX86_64.length).Contains (callReturn l)
    rw [← eq, ← addr]
    exact Quic.DerIntGet.contains_of_index _ valid bound)

theorem integerNoEarlier {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (enough : 64 ≤ (key (os := os) l g.cpu).signatureCapacity) {start slot resume : Nat}
    (which : slot = 0 ∨ slot = 32) (ret : resume = 126 ∨ resume = 168) :
    let p := key (os := os) l g.cpu
    ∀ e ∈ Quic.DerIntGet.X86_64.traceX86 (integerPublic p (address p.entry resume) start slot),
      e.pc ≠ callReturn l := by
  let p := key (os := os) l g.cpu
  have callee := integerGeometry (start := start) h.geometry h.stackAligned enough which ret rfl
  dsimp only
  intro e he eq
  obtain ⟨i, site, addr⟩ := (Quic.DerIntGet.X86_64.traceSafe callee (stackSizes os) e he).1
  apply h.geometry.returnOutside.2
  change (region p.integerEntry 215).Contains (callReturn l)
  rw [← eq, addr]
  exact Quic.DerIntGet.contains_of_index _ callee.codeValid
    (Quic.DerIntGet.X86_64.offsetWithin i site)

def publicTrace (p : Public) : List Access :=
  if p.foundCapacity < 8 ∨ p.signatureCapacity < 64 then sizingTrace p
  else if (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p then rejectTrace p
  else acceptedTrace p

def Publication (p : Public) (before : Mem) (t : Cpu) : Prop :=
  if p.foundCapacity < 8 ∨ p.signatureCapacity < 64 then t.regs.rax = 1 ∧ t.mem = before
  else PublishedResult p t ∧ ByteFrame (PublicationWrites p) before t.mem

theorem publicationWitness {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registration : RegisteredInteger os) :
    let p := key (os := os) l g.cpu
    ∃ t, (registered os).run l g (publicTrace p) t ∧ Publication p g.cpu.mem t.cpu ∧
      MappedCalls (os := os) l g (publicTrace p) t ∧ (registered os).abi l g t := by
  let p := key (os := os) l g.cpu
  change ∃ t, (registered os).run l g (publicTrace p) t ∧ Publication p g.cpu.mem t.cpu ∧
      MappedCalls (os := os) l g (publicTrace p) t ∧ (registered os).abi l g t
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · obtain ⟨t, run, mapped, abi, status, same⟩ := sizingFailure h short
    exact ⟨t, by simpa only [publicTrace, if_pos short] using run,
      by simpa only [Publication, if_pos short] using And.intro status same,
      by simpa only [publicTrace, if_pos short] using mapped, abi⟩
  · have enough : 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity := by omega
    by_cases invalid : (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p
    · obtain ⟨t, wrapper, result, frame, abi⟩ := executeRejectedHeader h enough invalid
      simp only [publicTrace, if_neg short, if_pos invalid, Publication]
      exact ⟨{g with cpu := t}, ⟨wrapper.1, result.pc, wrapperNoEarlier h (rejectSites p), rfl⟩,
        ⟨result, frame⟩, Or.inl wrapper, ⟨result.pc, result.live, result.sp, abi⟩⟩
    · have bounded : 8 ≤ p.count ∧ p.count ≤ 72 := by omega
      have passes : sequencePassed p := Classical.byContradiction (fun bad => invalid (Or.inr bad))
      obtain ⟨t, run, result, frame, mapped, abi⟩ := executePublishedHeader h registration enough bounded passes
      have noEarlier : ∀ e ∈ acceptedTrace p, e.pc ≠ callReturn l :=
        acceptedTraceAll (fun _ => wrapperNoEarlier h)
          (integerNoEarlier h enough.2 (Or.inl rfl) (Or.inl rfl))
          (integerNoEarlier h enough.2 (Or.inr rfl) (Or.inr rfl))
      simp only [publicTrace, if_neg short, if_neg invalid, Publication]
      exact ⟨{g with cpu := t}, ⟨run, result.pc, noEarlier, rfl⟩,
        ⟨result, frame⟩, mapped, ⟨result.pc, result.live, result.sp, abi⟩⟩

theorem allPublications {os : OS} {l : Load os.profile} {g t : Invocation} {es : List Access}
    (h : Loaded os l g) (registration : RegisteredInteger os) (run : (registered os).run l g es t) :
    let p := key (os := os) l g.cpu
    es = publicTrace p ∧ Publication p g.cpu.mem t.cpu ∧ MappedCalls (os := os) l g es t ∧
      (registered os).abi l g t := by
  obtain ⟨actual, executed, output, mapped, abi⟩ := publicationWitness h registration
  obtain ⟨trace, finish⟩ := unique run.1 executed.1 run.2.1 executed.2.1 run.2.2.1 executed.2.2.1
  have exactState : t = actual := by rw [run.2.2.2, executed.2.2.2, finish]
  subst es t
  exact ⟨rfl, output, mapped, abi⟩

end Quic.DerSigGet.X86_64
