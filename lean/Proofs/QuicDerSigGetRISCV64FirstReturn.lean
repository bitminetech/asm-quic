import Proofs.QuicDerSigGetRISCV64Output

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Quic.DerSigGet.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.DerIntGet (Access address callReturn region)
open Quic.DerIntGet.RISCV64 (reg traceRV traceSafe siteBound)

theorem acceptedTraceAll {p : Public} {P : Access → Prop}
    (wrapper : ∀ es, Sites p es → ∀ e ∈ es, P e)
    (first : ∀ e ∈ firstIntegerTrace p, P e)
    (second : ∀ e ∈ secondIntegerTrace p (integerNext p 2), P e) :
    ∀ e ∈ acceptedTrace p, P e := by
  intro e he
  unfold acceptedTrace at he
  simp only [List.mem_append] at he
  rcases he with (a | b) | c
  · exact wrapper _ (firstCallSites p) e a
  · exact first e b
  · split at c
    · exact wrapper _ (appendSites (nextSites p) (rejectSites p)) e c
    · simp only [List.mem_append] at c
      rcases c with (a | b) | c
      · exact wrapper _ (secondCallSites p) e a
      · exact second e b
      · exact wrapper _ (finishSites p _) e c

theorem wrapperNoEarlier {l g} (h : Loaded l g)
    {es : List Access} (sites : Sites (key l g) es) :
    ∀ e ∈ es, e.pc ≠ callReturn l := by
  let p := key l g
  intro e he eq
  obtain ⟨i, mem, addr⟩ := List.mem_map.mp (sites e he)
  have bound := (by decide : ∀ i ∈ offsetsRISCV64, i < imageRISCV64.length) i mem
  have valid := h.geometry.valid (region p.entry imageRISCV64.length) (by simp [p])
  exact h.geometry.returnOutside.1 (by
    change (region p.entry imageRISCV64.length).Contains (callReturn l)
    rw [← eq, ← addr]
    exact Quic.DerIntGet.contains_of_index _ valid bound)

theorem integerNoEarlier {l g} (h : Loaded l g)
    (enough : 64 ≤ (key l g).signatureCapacity) {start slot resume : Nat}
    (which : slot = 0 ∨ slot = 32) (ret : resume = 128 ∨ resume = 164) :
    let p := key l g
    ∀ e ∈ traceRV (integerPublic p (address p.entry resume) start slot),
      e.pc ≠ callReturn l := by
  let p := key l g
  have callee := integerGeometry (start := start) h.geometry h.stackAligned enough which ret rfl
  dsimp only
  intro e he eq
  obtain ⟨i, site, addr⟩ := (traceSafe callee e he).1
  apply h.geometry.returnOutside.2
  change (region p.integerEntry 244).Contains (callReturn l)
  rw [← eq, addr]
  exact Quic.DerIntGet.contains_of_index _ callee.codeValid (siteBound site)

def publicTrace (p : Public) : List Access :=
  if short p then sizingTrace p
  else if badCount p ∨ ¬ sequencePassed p then fullRejectTrace p
  else acceptedTrace p

def Publication (p : Public) (g : Invocation) (t : RAMMachine) : Prop :=
  if short p then reg t .x10 = 1 ∧ ByteFrame g p.stackWritable.Contains g.machine t
  else reg t .x10 = 0 ∧ PublishedResult p g t ∧ ByteFrame g (PublicationWrites p) g.machine t

theorem publicationWitness {l g} (h : Loaded l g) (registration : RegisteredInteger) :
    let p := key l g
    ∃ t, registered.run l g (publicTrace p) t ∧ Publication p g t.machine ∧
      MappedCalls l g (publicTrace p) t ∧ registered.abi l g t := by
  let p := key l g
  change ∃ t, registered.run l g (publicTrace p) t ∧ Publication p g t.machine ∧
      MappedCalls l g (publicTrace p) t ∧ registered.abi l g t
  by_cases small : short p
  · obtain ⟨pre, f, ranPrefix, stage, saved, scope⟩ := capacityPrefix h
    change Stage l g pre (if short p then 184 else 32) f (callReturn l) at stage
    rw [if_pos small] at stage
    obtain ⟨t, tail, pc, next, status, same, frame⟩ := sizingTail stage h saved.sp saved.savedLink
    have path : Executes (sizingTrace p) g.machine t := by
      simpa only [sizingTrace, List.append_assoc] using ranPrefix.append tail
    have wrapper := wrapperRunOfSites h path (sizingSites p)
    simp only [publicTrace, Publication, if_pos small]
    exact ⟨{g with machine := t}, ⟨rfl, path, pc, wrapperNoEarlier h (sizingSites p)⟩,
      ⟨status, scope.memRight same⟩, Or.inl wrapper, ⟨pc, next, frame⟩⟩
  · have enough : 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity := by unfold short at small; omega
    by_cases invalid : badCount p ∨ ¬ sequencePassed p
    · obtain ⟨t, wrapper, ret, result, frame⟩ := executeRejectedHeader h small enough.1 invalid
      have sites := appendSites (headerSites p) (rejectSites p)
      simp only [publicTrace, Publication, if_neg small, if_pos invalid]
      exact ⟨{g with machine := t}, ⟨rfl, wrapper.1, ret.pc, wrapperNoEarlier h sites⟩,
        ⟨ret.code, result, frame⟩, Or.inl wrapper, ⟨ret.pc, ret.next, ret.frame⟩⟩
    · have bounded : 8 ≤ p.count ∧ p.count ≤ 72 :=
        ⟨Nat.le_of_not_gt (fun lo => invalid (Or.inl (Or.inl lo))),
          Nat.le_of_not_gt (fun hi => invalid (Or.inl (Or.inr hi)))⟩
      have passes : sequencePassed p := Classical.byContradiction (fun bad => invalid (Or.inr bad))
      obtain ⟨t, run, ret, result, frame, mapped⟩ :=
        executePublishedHeader h registration small invalid enough bounded passes
      have noEarlier : ∀ e ∈ acceptedTrace p, e.pc ≠ callReturn l :=
        acceptedTraceAll (fun _ => wrapperNoEarlier h)
          (integerNoEarlier h enough.2 (Or.inl rfl) (Or.inl rfl))
          (integerNoEarlier h enough.2 (Or.inr rfl) (Or.inr rfl))
      simp only [publicTrace, Publication, if_neg small, if_neg invalid]
      exact ⟨{g with machine := t}, ⟨rfl, run, ret.pc, noEarlier⟩,
        ⟨ret.code, result, frame⟩, mapped, ⟨ret.pc, ret.next, ret.frame⟩⟩

theorem allPublications {l g t es} (h : Loaded l g) (registration : RegisteredInteger)
    (run : registered.run l g es t) :
    let p := key l g
    es = publicTrace p ∧ Publication p g t.machine ∧ MappedCalls l g es t ∧ registered.abi l g t := by
  obtain ⟨actual, executed, output, mapped, abi⟩ := publicationWitness h registration
  obtain ⟨trace, finish⟩ := Quic.DerIntGet.RISCV64.Executes.unique run.2.1 executed.2.1
    run.2.2.1 executed.2.2.1 run.2.2.2 executed.2.2.2
  have exactState : t = actual := by rw [run.1, executed.1, finish]
  subst es t
  exact ⟨rfl, output, mapped, abi⟩

end Quic.DerSigGet.RISCV64
