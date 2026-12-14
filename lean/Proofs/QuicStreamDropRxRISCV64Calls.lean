import Proofs.QuicStreamDropRxRISCV64Entry

noncomputable section
namespace Quic.StreamDropRx.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDropRx.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


open Quic.HeapFree.Registered (Linked Leases)
open Quic.HeapFree.RISCV64 (imageBytes siteWrite siteRead LoadedEntry)
open Quic.HeapFree (allocatedBlock after writes)

def CallSafe (a : Invocation) (s : RAMMachine) : Prop :=
  s.regs.get? .PC = some a.callee.actualEntry →
  ∃ invocation : HInvocation, invocation.initial = s ∧ invocation.extent = a.extent ∧
    invocation.physical = a.physical ∧ invocation.footprint = a.footprint ∧
    reg s .x10 = (buffers a).state ∧ reg s .x11 = reg a.initial .x2 - 16 ∧
    LoadedEntry a.callee invocation

theorem wrapperBound {i : Nat} (site : i ∈ rvSites) : i < 58 := by
  have bound : ∀ j ∈ rvSites, j < 58 := by decide +kernel
  exact bound _ site

theorem wrapperIn (geo : Geometry .linuxRV p)
    {i : Nat} (site : i ∈ rvSites) : (p.code .linuxRV).Contains (address p.entry i) :=
  address_inside _ geo.codeValid (wrapperBound site)

theorem calleeIn (geo : Geometry .linuxRV p)
    {i : Nat} (site : i ∈ Quic.HeapFree.RISCV64.sites) :
    (p.callee .linuxRV).Contains (address p.heapEntry i) :=
  address_inside _ geo.heapCodeValid (by
    change i < 196
    have := Quic.HeapFree.RISCV64.site_bound site
    omega)

theorem apart {p : Buffers} (geo : Geometry .linuxRV p)
    {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ Quic.HeapFree.RISCV64.sites) :
    address p.entry i ≠ address p.heapEntry j := by
  intro eq
  exact geo.codeApart _ (wrapperIn geo hi) (eq ▸ calleeIn geo hj)

theorem wrapperInj {base : Address} {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ rvSites)
    (eq : address base i = address base j) : i = j := by
  have small := wrapperBound hi
  have small' := wrapperBound hj
  have both := congrArg (· - base) eq
  simp only [address,BitVec.add_comm base,BitVec.add_sub_cancel] at both
  have z := congrArg BitVec.toNat both
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
  exact z

theorem first_return_unique {p : Buffers} (geo : Geometry .linuxRV p)
    {s u t : RAMMachine} {xs ys} (x : Steps p.entry p.heapEntry xs s u)
    (y : Steps p.entry p.heapEntry ys s t) (hu : u.regs.get? .PC = some p.ret) (ht : t.regs.get? .PC = some p.ret) :
    xs = ys ∧ u = t := by
  have wrap {i} (site : i ∈ rvSites) : p.ret ≠ address p.entry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ wrapperIn geo site)
  have heap {i} (site : i ∈ Quic.HeapFree.RISCV64.sites) : p.ret ≠ address p.heapEntry i := fun eq =>
    geo.returnSeparate _ (by simp) (eq ▸ calleeIn geo site)
  induction x generalizing ys t with
  | stop s =>
    cases y with
    | stop => exact ⟨rfl,rfl⟩
    | wrapper site pc _ _ => exact False.elim (wrap site (Option.some.inj (hu.symm.trans pc)))
    | callee site pc _ _ => exact False.elim (heap site (Option.some.inj (hu.symm.trans pc)))
  | wrapper hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (wrap hi (Option.some.inj (ht.symm.trans pc)))
    | callee hj pc' _ _ => exact False.elim (apart geo hi hj (Option.some.inj (pc.symm.trans pc')))
    | wrapper hj pc' other tail =>
      have same := wrapperInj hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have eq := loaded.symm.trans other
      cases eq
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩
  | callee hi pc loaded _ ih =>
    cases y with
    | stop => exact False.elim (heap hi (Option.some.inj (ht.symm.trans pc)))
    | wrapper hj pc' _ _ => exact False.elim (apart geo hj hi (Option.some.inj (pc'.symm.trans pc)))
    | callee hj pc' other tail =>
      have same := Quic.HeapFree.RISCV64.site_injective hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have eq := loaded.symm.trans other
      cases eq
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih tail hu ht
      exact ⟨rfl,rfl⟩


inductive Checked (P : RAMMachine → Prop) (wrapper callee : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop {s : RAMMachine} (safe : P s) : Checked P wrapper callee [] s s
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (safe : P s) (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : Checked P wrapper callee events u t) :
      Checked P wrapper callee (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t
  | callee {s u t : RAMMachine} {off : Nat} {events : List Event}
      (safe : P s) (site : off ∈ Quic.HeapFree.RISCV64.sites)
      (pc : s.regs.get? .PC = some (callee + BitVec.ofNat 64 off))
      (executed : Quic.HeapFree.RISCV64.retire.run s = .ok true u)
      (tail : Checked P wrapper callee events u t) :
      Checked P wrapper callee
        (Quic.HeapFree.RISCV64.observe (callee + BitVec.ofNat 64 off) off s :: events) s t

theorem Checked.steps {P : RAMMachine → Prop} {p : Buffers} {s t : RAMMachine} {events}
    (h : Checked P p.entry p.heapEntry events s t) : Steps p.entry p.heapEntry events s t := by
  induction h with
  | stop => exact .stop _
  | wrapper _ site pc loaded _ ih => exact .wrapper site pc loaded ih
  | callee _ site pc loaded _ ih => exact .callee site pc loaded ih

theorem Checked.append {P : RAMMachine → Prop} {p : Buffers} {s t u : RAMMachine} {xs ys}
    (a : Checked P p.entry p.heapEntry xs s t) (b : Checked P p.entry p.heapEntry ys t u) :
    Checked P p.entry p.heapEntry (xs ++ ys) s u := by
  induction a with
  | stop => exact b
  | wrapper h site pc loaded _ ih => exact .wrapper h site pc loaded (ih b)
  | callee h site pc loaded _ ih => exact .callee h site pc loaded (ih b)

theorem Checked.head {P : RAMMachine → Prop} {p : Buffers} {s t : RAMMachine} {es}
    (h : Checked P p.entry p.heapEntry es s t) : P s := by cases h <;> assumption

theorem Checked.cut {p : Buffers} (geo : Geometry .linuxRV p)
    {P : RAMMachine → Prop} {s v t : RAMMachine} {xs ys}
    (h : Checked P p.entry p.heapEntry (xs ++ ys) s t)
    (prefixPath : Steps p.entry p.heapEntry xs s v) : P v := by

  induction prefixPath generalizing t with
  | stop => exact h.head
  | @wrapper s mid v i xs hi pc loaded _ ih =>
    change Checked P p.entry p.heapEntry (observe (address p.entry i) i s :: (xs ++ ys)) s t at h
    generalize sameEs : (observe (address p.entry i) i s :: (xs ++ ys)) = all at h
    cases h with
    | stop => cases sameEs
    | callee _ hj pc' _ _ => exact False.elim (apart geo hi hj (Option.some.inj (pc.symm.trans pc')))
    | wrapper _ hj pc' other rest =>
      have same := wrapperInj hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have eq := loaded.symm.trans other
      cases eq
      subst_vars
      exact ih ((List.cons.inj sameEs).2.symm ▸ rest)
  | @callee s mid v i xs hi pc loaded _ ih =>
    change Checked P p.entry p.heapEntry (Quic.HeapFree.RISCV64.observe (address p.heapEntry i) i s :: (xs ++ ys)) s t at h
    generalize sameEs : (Quic.HeapFree.RISCV64.observe (address p.heapEntry i) i s :: (xs ++ ys)) = all at h
    cases h with
    | stop => cases sameEs
    | wrapper _ hj pc' _ _ => exact False.elim (apart geo hj hi (Option.some.inj (pc'.symm.trans pc)))
    | callee _ hj pc' other rest =>
      have same := Quic.HeapFree.RISCV64.site_injective hi hj (Option.some.inj (pc.symm.trans pc'))
      subst_vars
      have eq := loaded.symm.trans other
      cases eq
      subst_vars
      exact ih ((List.cons.inj sameEs).2.symm ▸ rest)
theorem Checked.noCalls {a : Invocation} {s t : RAMMachine} {events}
    (path : Steps (buffers a).entry (buffers a).heapEntry events s t)
    (away : ∀ e ∈ events, e.pc ≠ (buffers a).heapEntry)
    (last : CallSafe a t) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry events s t := by
  induction path with
  | stop => exact .stop last
  | wrapper site pc loaded _ ih =>
    apply Checked.wrapper _ site pc loaded (ih (fun e mem => away e (List.mem_cons_of_mem _ mem)) last)
    intro isEntry
    exact False.elim (away _ List.mem_cons_self (Option.some.inj (pc.symm.trans isEntry)))
  | callee site pc loaded _ ih =>
    apply Checked.callee _ site pc loaded (ih (fun e mem => away e (List.mem_cons_of_mem _ mem)) last)
    intro isEntry
    exact False.elim (away _ List.mem_cons_self (Option.some.inj (pc.symm.trans isEntry)))

theorem Checked.oneCall {a : Invocation} {s t : RAMMachine} {first : Event} {events}
    (path : Steps (buffers a).entry (buffers a).heapEntry (first :: events) s t)
    (away : ∀ e ∈ events, e.pc ≠ (buffers a).heapEntry)
    (head : CallSafe a s) (last : CallSafe a t) :
    Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry (first :: events) s t := by
  cases path with
  | wrapper site pc loaded tail => exact .wrapper head site pc loaded (Checked.noCalls tail away last)
  | callee site pc loaded tail => exact .callee head site pc loaded (Checked.noCalls tail away last)


theorem CallSafe.wrapperPC (geo : Geometry .linuxRV (buffers a)) {off : Nat}
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (address (buffers a).entry off)) :
    CallSafe a s := by
  intro eq
  apply False.elim
  apply apart geo site (j := 0) (by decide)
  exact (Option.some.inj (pc.symm.trans eq)).trans (BitVec.add_zero _).symm

theorem CallSafe.returnPC (geo : Geometry .linuxRV (buffers a))
    (pc : s.regs.get? .PC = some (buffers a).ret) : CallSafe a s := by
  intro eq
  have h : (buffers a).ret = address (buffers a).heapEntry 0 :=
    (Option.some.inj (pc.symm.trans eq)).trans (BitVec.add_zero _).symm
  exact False.elim (geo.returnSeparate _ (by simp) (h ▸ calleeIn geo (i := 0) (by decide)))

def Sites (p : Buffers) (es : List Event) (offsets : List Nat) : Prop :=
  es.map Event.pc = offsets.map (address p.entry)

theorem sites_away {p : Buffers} (geo : Geometry .linuxRV p)
    {es : List Event} {offsets : List Nat} (sites : Sites p es offsets)
    (fits : ∀ off ∈ offsets, off ∈ rvSites) :
    ∀ e ∈ es, e.pc ≠ p.heapEntry := by
  intro e mem eq
  have found : e.pc ∈ offsets.map (address p.entry) := sites ▸ List.mem_map_of_mem mem
  obtain ⟨off,hit,same⟩ := List.mem_map.mp found
  apply apart geo (fits _ hit) (j := 0) (by decide)
  exact (same.trans eq).trans (BitVec.add_zero _).symm


end Quic.StreamDropRx.RISCV64
