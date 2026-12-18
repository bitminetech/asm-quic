import Proofs.QuicPeerStreamRISCV64Trial

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

def Arrives (a : Invocation) (s : RAMMachine) (out : Outcome) : Prop :=
  ∃ m, Publish a m s (BitVec.ofNat 64 out.error) (BitVec.ofNat 64 out.offset) ∧
    Agree a.b.extent (view m a.b.state) out.arena

theorem success_cost (a : Invocation) : cost (successSteps a) ≤ 8 := by
  simp only [successSteps,cost_append,cost_steps,statusLog,bumpLog,repeatTestLog,
    List.length_cons,List.length_nil]
  decide

theorem loop_run (e : Loaded load a) (grant : CreateLease a)
    (later : Nat) {y : Bytes} {xs : List Nat}
    (c : Cursor a m i s) (same : Agree a.b.extent (view m a.b.state) y)
    (dir : Directory a.input.layout a.b.extent y xs)
    (limit : i + later = ordinal a.input) :
    let path := loopEvents a (plan a.input.layout (initiator a.input) y i later)
    ∃ t, Route engine .linuxRV a.b (children a) path s t ∧
      cost path ≤ loopBudget a.input.layout xs.length ∧
      Arrives a t (openThrough a.input.layout (initiator a.input) y i later) := by
  dsimp only
  induction later generalizing m i s y xs with
  | zero =>
    have small := ordinalBound a.input
    have ok : i < 2^60 := by omega
    obtain ⟨u,path,bound,h,code,eq⟩ := trial_run e grant c ⟨ok,grant.heap,y,xs,same,dir⟩
    dsimp only at path bound code eq
    rw [plan,openThrough]
    cases pick : StreamNew.selected a.input.layout y with
    | none =>
      rw [pick] at path bound
      unfold StreamNew.status at code
      unfold StreamNew.result at eq
      rw [pick] at code eq
      obtain ⟨t,stop,done⟩ := capacity_run e h code
      refine ⟨t,path.append stop,?_,_,done,eq⟩
      apply Nat.le_trans _ (budget_one _ _)
      simp only [loopEvents,turnBudget,cost_append,cost_steps,statusLog,exhaustedLog,List.length_cons,List.length_nil]
      omega
    | some off =>
      obtain ⟨j,rfl,_⟩ := StreamNew.first pick
      rw [pick] at path bound
      unfold StreamNew.status at code
      rw [pick] at code
      obtain ⟨v,z,advance,r,pc,bit,lim,cur,zero,next⟩ := success_run e h code ok eq pick
      have directory := dir.insert (initiatorBound a.input) ok pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide),loopEvents]
      rw [if_neg (show ¬ i+1 ≤ ordinal a.input by omega)] at pc
      obtain ⟨t,last,done⟩ := lastSlot e r pc zero next directory
      refine ⟨t,path.append (advance.append (.block last (lastSlotLogScope e))),?_,z,done,next⟩
      apply Nat.le_trans _ (budget_one _ _)
      have := success_cost a
      simp only [turnBudget,cost_append,cost_steps,lastSlotLog,List.length_cons,List.length_nil]
      omega
  | succ later ih =>
    have small := ordinalBound a.input
    have ok : i < 2^60 := by omega
    obtain ⟨u,path,bound,h,code,eq⟩ := trial_run e grant c ⟨ok,grant.heap,y,xs,same,dir⟩
    dsimp only at path bound code eq
    rw [plan,openThrough]
    cases pick : StreamNew.selected a.input.layout y with
    | none =>
      rw [pick] at path bound
      unfold StreamNew.status at code
      unfold StreamNew.result at eq
      rw [pick] at code eq
      obtain ⟨t,stop,done⟩ := capacity_run e h code
      refine ⟨t,path.append stop,?_,_,done,eq⟩
      apply Nat.le_trans _ (budget_one _ _)
      simp only [loopEvents,turnBudget,cost_append,cost_steps,statusLog,exhaustedLog,List.length_cons,List.length_nil]
      omega
    | some off =>
      obtain ⟨j,rfl,_⟩ := StreamNew.first pick
      rw [pick] at path bound
      unfold StreamNew.status at code
      rw [pick] at code
      obtain ⟨v,z,advance,r,pc,bit,lim,cur,zero,next⟩ := success_run e h code ok eq pick
      have directory := dir.insert (initiatorBound a.input) ok pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide),loopEvents]
      rw [if_pos (show i+1 ≤ ordinal a.input by omega)] at pc
      obtain ⟨t,run,rest,done⟩ := ih ⟨r,pc,bit,lim,cur⟩ next directory (by omega)
      refine ⟨t,path.append (advance.append run),?_,done⟩
      rw [cost_append,cost_append,budget_step (lengthBound directory)]
      have := success_cost a
      rw [List.length_cons] at rest
      unfold turnBudget
      omega

end Quic.PeerStream.RISCV64
