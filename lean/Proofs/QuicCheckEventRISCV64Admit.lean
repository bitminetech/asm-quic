import Proofs.QuicCheckEventRISCV64Passed

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


set_option linter.unusedSimpArgs false

open Quic.CheckAddr.RISCV64 (Context CallState offsets)
variable {i j : Nat}

def scope (c : Call) (v : Address) (n : Nat) (access : MemoryAccessType mem_payload) :=
  (∃ k ∈ offsets, let pc := atByte (c.g.d.a.entry-48) k
    access = .InstructionFetch () ∧ ((v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc+2 ∧ n = 2))) ∨
  (n = 8 ∧ (∃ k, k % 8 = 0 ∧ k + 8 ≤ c.g.d.a.count ∧ v = atByte c.g.d.a.event k) ∧
    access = .Load .Data)

theorem sameWord (h : Kept c s) {k : Nat} (fit : k+8 ≤ c.g.d.a.count) :
    wordsAt c s (atByte c.g.d.a.event k) = wordsAt c c.g.s (atByte c.g.d.a.event k) :=
  (keptField h fit).trans (keptField (initial c) fit).symm

theorem readable (w : Window c.g.d i j 8) (h : Passed c i j s) (v : Address)
    (place : v = atByte c.g.d.a.event i ∨ v = atByte c.g.d.a.event i + 8#64) :
    scope c v 8 (.Load .Data) ∧ OrdinaryRead (mapping c.g c.g.s) s v 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s := by
  have fit : ∃ k, k % 8 = 0 ∧ k+8 ≤ c.g.d.a.count ∧ v = atByte c.g.d.a.event k := by
    have := w.alignment
    have := w.size
    rcases place with eq | eq
    · exact ⟨i,w.alignment,by omega,eq⟩
    · exact ⟨i+8,by omega,by omega,eq.trans (eventPort c i)⟩
  obtain ⟨read,identity,_⟩ := c.grants.loads s h.kept.st v (.inl ⟨rfl,.inr (.inr fit)⟩)
  refine ⟨.inr ⟨rfl,fit,rfl⟩,?_,identity⟩
  obtain ⟨k,_,ok,rfl⟩ := fit
  obtain ⟨p,tr,mem⟩ := read.mapped
  refine ⟨p,tr,?_⟩
  have eq := sameWord h.kept ok
  unfold wordsAt at eq
  rw [← eq];exact mem

theorem nestedAligned (c : Call) (k : Nat) (hk : k ∈ offsets) :
    Sail.BitVec.access (atByte (c.g.d.a.entry-48) k) 0 = 0#1 := by
  rw [← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  have ok : offsets.all (fun j =>
      decide (Sail.BitVec.access (atByte (Linked.entry .linuxRV + 0-48) j) 0 = 0#1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok k hk)

def childState (c : Call) (s : RAMMachine) (i j : Nat) : CallState :=
  ⟨s,c.g.d.a.entry-48,atByte c.g.d.a.event i,c.g.d.a.output,
    wordsAt c c.g.s (atByte c.g.d.a.event i),wordsAt c c.g.s (atByte c.g.d.a.event i+8),
    c.g.physical c.g.d.a.output,atByte c.g.d.a.entry j+4⟩

def context (w : Window c.g.d i j 8) (h : Passed c i j s)
    (even : Sail.BitVec.access (atByte c.g.d.a.entry j+4) 0 = 0#1) : Context := by
  have ctrl := c.grants.controls _ h.kept.st
  have tr := c.grants.translation _ h.kept.st
  have inText (k : Nat) (hk : k < 40) :
      (c.g.d.a.callee .linuxRV).Contains (atByte (c.g.d.a.entry-48) k) :=
    member (r := c.g.d.a.callee .linuxRV) (c.g.d.text _ (by simp)).1 (i := k) hk
  refine {
    p := childState c s i j
    mapping := mapping c.g c.g.s
    footprint := c.g.footprint
    scope := scope c
    platform := c.grants.scope s h.kept.st _ (fun _ _ _ p => p)
    wordPlatform := c.grants.wordPlatform s h.kept.st
    separate := ?_
    pc := h.pc
    inputReg := h.data
    outputReg := h.dest
    linkReg := h.link
    stack := base c
    stackReg := h.sp
    stackAligned := ?_
    targetAligned := even
    misa := ctrl.1
    supervisor := ctrl.2.1
    machine := ctrl.2.2.1
    privilege := ctrl.2.2.2.1
    mstatus := ?_
    mode := ?_
    inputAligned := w.aligned
    outputAligned := c.g.d.aligned.2.2.1
    inputExtent := w.extent
    outputExtent := c.g.d.output
    codeExtent := (c.g.d.text (c.g.d.a.callee .linuxRV) (by simp)).1
    inputReadable := w.readable
    codeExecutable := fun k hk => (c.g.d.text _ (by simp)).2.2.2 _ (inText k hk)
    outputInput := ?_
    outputCode := ?_
    codeAligned := nestedAligned c
    codeScope := ?_
    code := c.grants.nestedFetch _ h.kept.st
    loadScope := fun a pos => (readable w h a pos).1
    load := fun a pos => (readable w h a pos).2.1
    unmasked := fun a pos => (readable w h a pos).2.2
    family := rfl
    port := rfl
    output := c.grants.stores _ h.kept.st _ (outWrite c) }
  · intro k hk
    have sep := c.grants.writesApart _ (outWrite c) k hk
    rw [c.grants.writeLinear _ (outWrite c) k hk] at sep
    exact sep
  · unfold base
    rw [frameBase c.g.d]
    have a : c.g.d.a.sp.toNat % 16 = 0 := c.g.d.aligned.2.2.2
    have := c.g.d.stack.1
    omega
  · obtain ⟨status,_,a,b,_⟩ := tr
    exact ⟨status,a,b⟩
  · obtain ⟨_,mode,_,_,a⟩ := tr
    exact ⟨mode,a⟩
  · intro a b ha hb eq
    apply w.dataApart _ (member c.g.d.output (i := a) ha)
    exact Eq.mpr (congrArg (Region.mk (atByte c.g.d.a.event i) 32).Contains eq) (member w.extent (i := b) hb)
  · intro a b ha hb eq
    apply (c.g.d.text _ (by simp)).2.1 _ (inText b hb)
    exact Eq.mp (congrArg c.g.d.a.result.Contains eq) (member c.g.d.output (i := a) ha)
  · intro k hk
    exact ⟨.inl ⟨k,hk,rfl,.inl ⟨rfl,.inl rfl⟩⟩,
      .inl ⟨k,hk,rfl,.inl ⟨rfl,.inr rfl⟩⟩,.inl ⟨k,hk,rfl,.inr ⟨rfl,rfl⟩⟩⟩

def nested (w : Window c.g.d i j 8) (h : Passed c i j s)
    (even : Sail.BitVec.access (atByte c.g.d.a.entry j+4) 0 = 0#1) : CheckAddr.RISCV64.State :=
  ⟨context w h even,s⟩

theorem admitted (w : Window c.g.d i j 8) (h : Passed c i j s)
    (even : Sail.BitVec.access (atByte c.g.d.a.entry j+4) 0 = 0#1) :
    CheckAddr.RISCV64.LoadedEntry w.child.nested (nested w h even) := by
  refine ⟨rfl,w.child.callee.symm,c.grants.nestedAligned,?_,w.callerValid,?_,w.callerApart⟩
  · rw [w.call];rfl
  · intro k hk
    apply (c.g.d.text (c.g.d.a.code .linuxRV) (by simp)).2.2.2
    apply w.inCaller
    rw [BitVec.add_assoc]
    change (Region.mk w.child.nested.actualCall 8).Contains
      (w.child.nested.actualCall + (BitVec.ofNat 64 4 + BitVec.ofNat 64 k))
    rw [← BitVec.ofNat_add]
    exact member w.callerValid (i := 4+k) (by change 4+k < 8;omega)

end Quic.CheckEvent.RVBody
