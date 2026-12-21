import Proofs.QuicPacketBuildRISCV64InitialRoute

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)


noncomputable def headerRoute (α : Type) (a : Invocation) : List (Observation (FrontLog α)) :=
  (formLog a.b).map Observation.step ++
    if a.b.space = 2 then (shortLog a.b).map Observation.step
    else ((longLog a.b).map Observation.step ++ (initialLog a.b).map Observation.step) ++
      if a.b.space = 0 then initialRoute α a else (lengthLog a.b).map Observation.step

def HeaderEnd (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) :=
  if a.b.space = 2 then NumberReady l a t (shortBytes a.b (bytes a a.initial)) 0
  else if a.b.space = 0 then
    if retryBudget a.b < retryCount a.b then Positioned l a t 486
    else NumberReady l a t (initialBytes a.b (bytes a a.initial)) 2
  else NumberReady l a t (longBytes a.b (bytes a a.initial)) 2

theorem headerCost {α : Type} (charge : α → Nat) (e : Loaded l a) :
    cost (frontCharge charge) (headerRoute α a) ≤ 8600 := by
  have := shortCost e.geometry
  have := longCost e.geometry
  have := initialCost charge a
  have : (formLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have : (initialLog a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have : (lengthLog a.b).length ≤ 8 := Nat.le_of_ble_eq_true rfl
  unfold headerRoute
  split
  · rw [costAppend,costSteps,costSteps];omega
  · split <;> simp only [costAppend,costSteps] <;> omega

theorem throughHeader (e : Loaded l a) (z : PutImage a) (rest : Children RAMMachine)
    (c : Recorded a l s) :
    ∃ t, Route engine .linuxRV a.b (frontChildren a z rest) (headerRoute rest.Log a) s t ∧
      HeaderEnd l a t := by
  obtain ⟨u,first,here⟩ := formBranch e c
  unfold headerRoute HeaderEnd
  by_cases short : a.b.space = 2
  · simp only [if_pos short] at here ⊢
    obtain ⟨t,run,res⟩ := shortPath e here
    exact ⟨t,.append (.block first (formScope e)) (.block run (shortScope e)),res⟩
  simp only [if_neg short] at here ⊢
  obtain ⟨v,head,start⟩ := longPath e here short
  obtain ⟨w,branch,pos⟩ := initialBranch e start
  have base : Route engine .linuxRV a.b (frontChildren a z rest)
      ((longLog a.b).map Observation.step ++ (initialLog a.b).map Observation.step) u w :=
    .append (.block head (longScope e)) (.block branch (initialScope e))
  by_cases init : a.b.space = 0
  · simp only [if_pos init] at pos ⊢
    obtain ⟨t,run,res⟩ := throughInitial e z rest pos
    exact ⟨t,.append (.block first (formScope e)) (base.append run),res⟩
  simp only [if_neg init] at pos ⊢
  have cur : LengthReady l a w (longBytes a.b (bytes a a.initial)) := by
    refine ⟨pos.active,pos.sprec,pos.placed,?_⟩
    rw [longBytes_size]
    exact pos.dst
  obtain ⟨t,write,res⟩ := lengthPath e cur (e.geometry.longFit _)
  exact ⟨t,.append (.block first (formScope e)) (base.append (.block write (lengthScope e))),res⟩

noncomputable def frontRoute (α : Type) (a : Invocation) : List (Observation (FrontLog α)) :=
  (clearRoute (Sum PutLog α) a ++ (recordLog a.b).map Observation.step) ++ headerRoute α a

theorem frontCost {α : Type} (charge : α → Nat) (e : Loaded l a) (lim : (zeroEvents a).length ≤ 806) :
    cost (frontCharge charge) (frontRoute α a) ≤ 9600 := by
  have before : cost (frontCharge charge) (clearRoute (Sum PutLog α) a) ≤ 950 := by
    rw [clearRoute,costAppend,costAppend,costAppend,costSteps]
    have first : cost (frontCharge charge)
        (spaceRoute (Sum ZeroLog (Sum PutLog α)) a.b a.b.selection a.initial) ≤ 120 := by
      rw [spaceRoute,costAppend,costAppend,costAppend]
      have beg : cost (frontCharge charge) (.step (observe a.b.entry 0 a.initial) ::
          (initLog a.b).map Observation.step) ≤ 40 := by
        have step (x : Event) (es : List Event) :
            cost (frontCharge charge) (.step x :: es.map Observation.step) = es.length + 1 := by
          change cost (frontCharge charge) ((x::es).map Observation.step) = _
          rw [costSteps,List.length_cons]
        rw [step]
        exact Nat.le_of_ble_eq_true rfl
      have pre : cost (frontCharge charge) ((prepareLog a.b).map Observation.step) ≤ 40 := by
        rw [costSteps];exact Nat.le_of_ble_eq_true rfl
      have jump : cost (frontCharge charge) [.step (callEvent a.b a.b.selection.call)] ≤ 1 := Nat.le_refl _
      have pn : cost (frontCharge charge) [.nested .space (.inl (pnTrace a.b a.b.selection))] ≤ 7 := by
        change (pnTrace a.b a.b.selection).length ≤ 7
        exact Nat.le_of_ble_eq_true rfl
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add beg pre) jump) pn) (by decide)
    have setup : (zeroSetupLog a.b).length ≤ 20 := Nat.le_of_ble_eq_true rfl
    have call : cost (frontCharge charge) [.step (callEvent a.b .clear)] ≤ 1 := Nat.le_refl _
    have child : cost (frontCharge charge) [.nested .clear (.inr (.inl (zeroEvents a)))] ≤ 806 := lim
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first setup) call) child) (by decide)
  have headBound := headerCost charge e
  have recordBound : (recordLog a.b).length ≤ 20 := Nat.le_of_ble_eq_true rfl
  rw [frontRoute,costAppend,costAppend,costSteps]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add before recordBound) headBound) (by decide)

theorem throughFront (e : Loaded l a) (space : SpaceImage a) (zero : ZeroImage a)
    (z : PutImage a) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (frontChildren a z rest) (frontRoute rest.Log a) a.initial t ∧
      HeaderEnd l a t ∧ (zeroEvents a).length ≤ 806 := by
  obtain ⟨s,clear,c,lim⟩ := throughClear e space zero (varintChildren a z rest)
  obtain ⟨u,step,ready⟩ := record e c
  obtain ⟨t,run,res⟩ := throughHeader e z rest ready
  exact ⟨t,(clear.append (.block step (recordScope e))).append run,res,lim⟩

end Quic.PacketBuild.RISCV64
