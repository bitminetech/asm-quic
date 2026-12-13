import Proofs.QuicStreamDropRxARM64Nested
import Proofs.QuicStreamDropRxARM64Prologue

namespace Quic.StreamDropRx.ARM64

open Arm64 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapFree.Registered (Event)

def CallSafe {os : OS} (a : Invocation os) (s : State) : Prop :=
  s.pc = a.callee.actualEntry →
  ∃ invocation : HInvocation, invocation.initial = s ∧ invocation.extent = a.extent ∧
    reg s 0 = (buffers a).state ∧ reg s 1 = a.initial.sp - 16 ∧
    Quic.HeapFree.ARM64.LoadedEntry a.callee invocation

inductive Checked (P : State → Prop) (wrapper callee : Address) : List Event → State → State → Prop where
  | stop {s : State} (safe : P s) : Checked P wrapper callee [] s s
  | wrapper {s u t : State} {i : Fin words.length} {events : List Event}
      (safe : P s) (pc : s.pc = wrapper + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program wrapper) s u)
      (tail : Checked P wrapper callee events u t) :
      Checked P wrapper callee (observe wrapper i.val s :: events) s t
  | callee {s u t : State} {i : HFin} {events : List Event}
      (safe : P s) (pc : s.pc = callee + BitVec.ofNat 64 (4 * i.val))
      (step : Step (Quic.HeapFree.ARM64.program callee) s u)
      (tail : Checked P wrapper callee events u t) :
      Checked P wrapper callee (Quic.HeapFree.ARM64.observe callee i.val s :: events) s t

theorem Checked.steps {P : State → Prop} {p : Buffers} {s t : State} {events}
    (h : Checked P p.entry p.heapEntry events s t) : Steps p.entry p.heapEntry events s t := by
  induction h with
  | stop => exact .stop _
  | wrapper _ pc step _ ih => exact .wrapper pc step ih
  | callee _ pc step _ ih => exact .callee pc step ih

theorem Checked.append {P : State → Prop} {p : Buffers} {s t u : State} {xs ys}
    (a : Checked P p.entry p.heapEntry xs s t) (b : Checked P p.entry p.heapEntry ys t u) :
    Checked P p.entry p.heapEntry (xs ++ ys) s u := by
  induction a with
  | stop => exact b
  | wrapper h pc step _ ih => exact .wrapper h pc step (ih b)
  | callee h pc step _ ih => exact .callee h pc step (ih b)

theorem Checked.head {P : State → Prop} {p : Buffers} {s t : State} {es}
    (h : Checked P p.entry p.heapEntry es s t) : P s := by cases h <;> assumption

theorem Checked.cut {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {P : State → Prop} {s v t : State} {xs ys}
    (h : Checked P p.entry p.heapEntry (xs ++ ys) s t)
    (prefixPath : Steps p.entry p.heapEntry xs s v) : P v := by
  have apart : ∀ i : Fin words.length, ∀ j : HFin,
      p.entry + BitVec.ofNat 64 (4 * i.val) ≠ p.heapEntry + BitVec.ofNat 64 (4 * j.val) := by
    intro i j eq
    exact geo.codeApart _ (wrapper_site_inside geo i) (eq ▸ callee_site_inside geo j)
  induction prefixPath generalizing t with
  | stop => exact h.head
  | @wrapper s u v i xs pc actual tail ih =>
    change Checked P p.entry p.heapEntry (observe p.entry i.val s :: (xs ++ ys)) s t at h
    generalize sameEs : (observe p.entry i.val s :: (xs ++ ys)) = all at h
    cases h with
    | stop => cases sameEs
    | @wrapper _ w _ j es hpc pc' step rest =>
      have same : i = j := wrapper_site_injective (pc.symm.trans pc')
      subst j
      have eq : u = w := wrapper_step_det actual step
      subst w
      exact ih ((List.cons.inj sameEs).2.symm ▸ rest)
    | @callee _ w _ j es hpc pc' step rest =>
      exact False.elim (apart i j (pc.symm.trans pc'))
  | @callee s u v i xs pc actual tail ih =>
    change Checked P p.entry p.heapEntry
      (Quic.HeapFree.ARM64.observe p.heapEntry i.val s :: (xs ++ ys)) s t at h
    generalize sameEs : (Quic.HeapFree.ARM64.observe p.heapEntry i.val s :: (xs ++ ys)) = all at h
    cases h with
    | stop => cases sameEs
    | @wrapper _ w _ j es hpc pc' step rest =>
      exact False.elim (apart j i (pc'.symm.trans pc))
    | @callee _ w _ j es hpc pc' step rest =>
      have same : i = j := Quic.HeapFree.ARM64.site_injective (pc.symm.trans pc')
      subst j
      have eq : u = w := Quic.HeapFree.ARM64.steps_det actual step
      subst w
      exact ih ((List.cons.inj sameEs).2.symm ▸ rest)

theorem Checked.noCalls {os : OS} {a : Invocation os} {s t : State} {events}
    (path : Steps (buffers a).entry (buffers a).heapEntry events s t)
    (away : ∀ e ∈ events, e.pc ≠ (buffers a).heapEntry)
    (last : CallSafe a t) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry events s t := by
  induction path with
  | stop => exact .stop last
  | wrapper pc step _ ih =>
    apply Checked.wrapper _ pc step (ih (fun e mem => away e (List.mem_cons_of_mem _ mem)) last)
    intro isEntry
    exact False.elim (away _ List.mem_cons_self (pc.symm.trans isEntry))
  | callee pc step _ ih =>
    apply Checked.callee _ pc step (ih (fun e mem => away e (List.mem_cons_of_mem _ mem)) last)
    intro isEntry
    exact False.elim (away _ List.mem_cons_self (pc.symm.trans isEntry))

theorem Checked.oneCall {os : OS} {a : Invocation os} {s t : State} {first : Event} {events}
    (path : Steps (buffers a).entry (buffers a).heapEntry (first :: events) s t)
    (away : ∀ e ∈ events, e.pc ≠ (buffers a).heapEntry)
    (head : CallSafe a s) (last : CallSafe a t) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry (first :: events) s t := by
  cases path with
  | wrapper pc step tail => exact .wrapper head pc step (Checked.noCalls tail away last)
  | callee pc step tail => exact .callee head pc step (Checked.noCalls tail away last)

theorem wrapper_event_away {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {e : Event} (within : Quic.HeapFree.Registered.inside (p.code os.profile) e.pc e.width)
    (positive : 0 < e.width) : e.pc ≠ p.heapEntry := by
  intro atHeap
  have wrap : (p.code os.profile).Contains e.pc := ⟨within.1, by have := within.2; omega⟩
  have heap : (p.callee os.profile).Contains e.pc := by
    rw [atHeap]
    have len := callee_size os p
    change p.heapEntry.toNat ≤ p.heapEntry.toNat ∧ p.heapEntry.toNat < p.heapEntry.toNat + (p.callee os.profile).size
    rw [len]
    omega
  exact geo.codeApart _ wrap heap

theorem CallSafe.wrapperPC {os : OS} {a : Invocation os} {s : State}
    (geo : Geometry os.profile (buffers a)) {off : Nat} (fit : off + 4 ≤ 76)
    (pc : s.pc = pcAt (buffers a) off) : CallSafe a s := by
  let p := buffers a
  have inside : Quic.HeapFree.Registered.inside (p.code os.profile) (pcAt p off) 4 :=
    Quic.HeapAlloc.Registered.inside_offset geo.codeValid
      (by change off + 4 ≤ (p.code os.profile).size; rwa [code_size]) (by decide)
  intro eq
  exact False.elim (wrapper_event_away (e := ⟨pcAt p off, 4, []⟩) geo inside (by change 0 < 4; decide) (pc.symm.trans eq))

end Quic.StreamDropRx.ARM64
