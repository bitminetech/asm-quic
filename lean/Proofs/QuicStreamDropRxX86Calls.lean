import Proofs.QuicStreamDropRxX86Release

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def CallSafe {os : OS} (a : Invocation os) (s : Cpu) : Prop :=
  s.rip = a.callee.actualEntry →
  ∃ invocation : HInvocation, invocation.initial = s ∧ invocation.extent = a.extent ∧
    invocation.readable = a.readable ∧ invocation.writable = a.writable ∧
    invocation.executable = a.executable ∧
    s.regs.rdi = (buffers a).state ∧ s.regs.rsi = a.initial.regs.rsp - 8 ∧
    Quic.HeapFree.X86_64.LoadedEntry a.callee invocation

theorem wrapperBound {i : Nat} (site : i ∈ x86Sites) : i < 75 := by
  have bound : ∀ j ∈ x86Sites, j < 75 := by decide +kernel
  exact bound _ site

theorem wrapperIn {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {i : Nat} (site : i ∈ x86Sites) : (p.code os.profile).Contains (addr p.entry i) :=
  address_inside p.entry geo.codeValid (by change i < (p.code os.profile).size; rw [code_size]; exact wrapperBound site)

theorem calleeIn {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {i : Nat} (site : i ∈ Quic.HeapFree.X86_64.sites) : (p.callee os.profile).Contains (addr p.heapEntry i) :=
  address_inside p.heapEntry geo.heapCodeValid (by
    change i < (p.callee os.profile).size
    rw [callee_size]
    exact Quic.HeapFree.X86_64.site_bound site)

theorem apart {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {i j : Nat} (hi : i ∈ x86Sites) (hj : j ∈ Quic.HeapFree.X86_64.sites) :
    addr p.entry i ≠ addr p.heapEntry j := by
  intro eq
  exact geo.codeApart _ (wrapperIn geo hi) (eq ▸ calleeIn geo hj)

theorem wrapperInj {base : Address} {i j : Nat} (hi : i ∈ x86Sites) (hj : j ∈ x86Sites)
    (eq : addr base i = addr base j) : i = j := by
  have small := wrapperBound hi
  have small' := wrapperBound hj
  have both := congrArg (· - base) eq
  simp only [addr,Quic.HeapFree.X86_64.addr,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

theorem first_return_unique {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {s u t : Cpu} {xs ys} (x : Steps p.entry p.heapEntry xs s u)
    (y : Steps p.entry p.heapEntry ys s t) (hu : u.rip = p.ret) (ht : t.rip = p.ret) :
    xs = ys ∧ u = t := by
  have wrap {i} (site : i ∈ x86Sites) : p.ret ≠ addr p.entry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ wrapperIn geo site)
  have heap {i} (site : i ∈ Quic.HeapFree.X86_64.sites) : p.ret ≠ addr p.heapEntry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ calleeIn geo site)
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper site pc _ _ _ => exact False.elim (wrap site (hu.symm.trans pc))
    | callee site pc _ _ _ => exact False.elim (heap site (hu.symm.trans pc))
  | wrapper hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (wrap hi (ht.symm.trans pc))
    | callee hj pc' _ _ _ => exact False.elim (apart geo hi hj (pc.symm.trans pc'))
    | wrapper hj pc' _ other tail =>
      have same := wrapperInj hi hj (pc.symm.trans pc')
      subst_vars
      have eq := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
  | callee hi pc _ loaded _ ih =>
    cases y with
    | stop => exact False.elim (heap hi (ht.symm.trans pc))
    | wrapper hj pc' _ _ _ => exact False.elim (apart geo hj hi (pc'.symm.trans pc))
    | callee hj pc' _ other tail =>
      have same := Quic.HeapFree.X86_64.site_injective hi hj (pc.symm.trans pc')
      subst_vars
      have eq := Option.some.inj (loaded.symm.trans other)
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩

inductive Checked (P : Cpu → Prop) (wrapper callee : Address) : List Event → Cpu → Cpu → Prop where
  | stop {s : Cpu} (safe : P s) : Checked P wrapper callee [] s s
  | wrapper {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (safe : P s) (site : off ∈ x86Sites) (pc : s.rip = addr wrapper off)
      (live : s.ms = none) (loaded : fetch wrapper off s = some i)
      (tail : Checked P wrapper callee events (step i s) t) :
      Checked P wrapper callee (observe wrapper off s :: events) s t
  | callee {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (safe : P s) (site : off ∈ Quic.HeapFree.X86_64.sites) (pc : s.rip = addr callee off)
      (live : s.ms = none) (loaded : Quic.HeapFree.X86_64.fetch callee s = some i)
      (tail : Checked P wrapper callee events (step i s) t) :
      Checked P wrapper callee (Quic.HeapFree.X86_64.observe callee off s :: events) s t

theorem Checked.steps {P : Cpu → Prop} {p : Buffers} {s t : Cpu} {events}
    (h : Checked P p.entry p.heapEntry events s t) : Steps p.entry p.heapEntry events s t := by
  induction h with
  | stop => exact .stop _
  | wrapper _ site pc live loaded _ ih => exact .wrapper site pc live loaded ih
  | callee _ site pc live loaded _ ih => exact .callee site pc live loaded ih

theorem Checked.append {P : Cpu → Prop} {p : Buffers} {s t u : Cpu} {xs ys}
    (a : Checked P p.entry p.heapEntry xs s t) (b : Checked P p.entry p.heapEntry ys t u) :
    Checked P p.entry p.heapEntry (xs ++ ys) s u := by
  induction a with
  | stop => exact b
  | wrapper h site pc live loaded _ ih => exact .wrapper h site pc live loaded (ih b)
  | callee h site pc live loaded _ ih => exact .callee h site pc live loaded (ih b)

theorem Checked.head {P : Cpu → Prop} {p : Buffers} {s t : Cpu} {es}
    (h : Checked P p.entry p.heapEntry es s t) : P s := by cases h <;> assumption

theorem Checked.cut {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {P : Cpu → Prop} {s v t : Cpu} {xs ys}
    (h : Checked P p.entry p.heapEntry (xs ++ ys) s t)
    (prefixPath : Steps p.entry p.heapEntry xs s v) : P v := by

  induction prefixPath generalizing t with
  | stop => exact h.head
  | @wrapper s v i ins xs hi pc _ loaded _ ih =>
    change Checked P p.entry p.heapEntry (observe p.entry i s :: (xs ++ ys)) s t at h
    generalize sameEs : (observe p.entry i s :: (xs ++ ys)) = all at h
    cases h with
    | stop => cases sameEs
    | callee _ hj pc' _ _ _ => exact False.elim (apart geo hi hj (pc.symm.trans pc'))
    | wrapper _ hj pc' _ other rest =>
      have same := wrapperInj hi hj (pc.symm.trans pc')
      subst_vars
      have eq := Option.some.inj (loaded.symm.trans other)
      subst_vars
      exact ih ((List.cons.inj sameEs).2.symm ▸ rest)
  | @callee s v i ins xs hi pc _ loaded _ ih =>
    change Checked P p.entry p.heapEntry (Quic.HeapFree.X86_64.observe p.heapEntry i s :: (xs ++ ys)) s t at h
    generalize sameEs : (Quic.HeapFree.X86_64.observe p.heapEntry i s :: (xs ++ ys)) = all at h
    cases h with
    | stop => cases sameEs
    | wrapper _ hj pc' _ _ _ => exact False.elim (apart geo hj hi (pc'.symm.trans pc))
    | callee _ hj pc' _ other rest =>
      have same := Quic.HeapFree.X86_64.site_injective hi hj (pc.symm.trans pc')
      subst_vars
      have eq := Option.some.inj (loaded.symm.trans other)
      subst_vars
      exact ih ((List.cons.inj sameEs).2.symm ▸ rest)
theorem Checked.noCalls {os : OS} {a : Invocation os} {s t : Cpu} {events}
    (path : Steps (buffers a).entry (buffers a).heapEntry events s t)
    (away : ∀ e ∈ events, e.pc ≠ (buffers a).heapEntry)
    (last : CallSafe a t) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry events s t := by
  induction path with
  | stop => exact .stop last
  | wrapper site pc live loaded _ ih =>
    apply Checked.wrapper _ site pc live loaded (ih (fun e mem => away e (List.mem_cons_of_mem _ mem)) last)
    intro isEntry
    exact False.elim (away _ List.mem_cons_self (pc.symm.trans isEntry))
  | callee site pc live loaded _ ih =>
    apply Checked.callee _ site pc live loaded (ih (fun e mem => away e (List.mem_cons_of_mem _ mem)) last)
    intro isEntry
    exact False.elim (away _ List.mem_cons_self (pc.symm.trans isEntry))

theorem Checked.oneCall {os : OS} {a : Invocation os} {s t : Cpu} {first : Event} {events}
    (path : Steps (buffers a).entry (buffers a).heapEntry (first :: events) s t)
    (away : ∀ e ∈ events, e.pc ≠ (buffers a).heapEntry)
    (head : CallSafe a s) (last : CallSafe a t) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry (first :: events) s t := by
  cases path with
  | wrapper site pc live loaded tail => exact .wrapper head site pc live loaded (Checked.noCalls tail away last)
  | callee site pc live loaded tail => exact .callee head site pc live loaded (Checked.noCalls tail away last)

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


theorem CallSafe.wrapperPC {os : OS} {a : Invocation os} {s : Cpu}
    (geo : Geometry os.profile (buffers a)) {off : Nat} (site : off ∈ x86Sites)
    (pc : s.rip = addr (buffers a).entry off) : CallSafe a s := by
  intro eq
  apply False.elim
  apply apart geo site (j := 0) (by decide)
  exact (pc.symm.trans eq).trans (BitVec.add_zero _).symm

end Quic.StreamDropRx.X86_64
