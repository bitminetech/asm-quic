import Proofs.QuicTPWriteRISCV64StageResult

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64

def stageValue (key v : Varint) (i : Fin 3) :=
  if i = 0 then smallWord key else if i = 1 then lengthWord v else smallWord v

def assembled (f : Fin 3 → StagePlan) :=
  (f 0).material.wire ++ (f 1).material.wire ++ (f 2).material.wire

def finalData (a : Invocation) (k : Fin 6) (s : RAMMachine) (bs : List (BitVec 8)) : FinishData :=
  let dst := field .linuxRV a.b 32
  ⟨frameBase a.b,17,dst,a.physical dst,continuation (a.calls k),savedWords s,
    material a (dst+8) (temp a.b 112) bs⟩

def planFor (a : Invocation) (k : Fin 6) (s : RAMMachine) (key v : Varint)
    (w : Vlen.RISCV64.EntryContext) (f : Fin 3 → StagePlan) : CallPlan :=
  ⟨setupData a.b key v,a.b.childSP .linuxRV,field .linuxRV a.b 0,field .linuxRV a.b 16,
    continuation (a.calls k),slot a,savedWords s,saveAddr a,w,f,finalData a k s (assembled f)⟩

def Chain (a : Invocation) (key v : Varint) (p : CallPlan) :=
  ∀ i : Fin 3, Segment a (stageStart (a.b.child .integer) p i) i (stageOffset p i)
    (stageValue key v i) (p.stage i)

theorem AfterLength.chain {w : Vlen.RISCV64.EntryContext}
    (h : AfterLength a s key v (widthReturn w)) (e : Loaded l a) (z : Environment a) (k : Fin 6) :
    ∃ f, Chain a key v (planFor a k s key v w f) := by
  obtain ⟨p,hp⟩ := StageStart.certify (n := 0) h.start e z (by decide) (smallWord_valid key)
  have first := hp.result e z
  rw [Nat.zero_add] at first
  have valid : (lengthWord v).toNat < 2^62 :=
    TPInt.widthWord_valid _ (smallWord_valid v)
  have one := hp.size
  obtain ⟨q,hq⟩ := (h.second e first).certify e z (by omega) valid
  have two := hq.size
  obtain ⟨r,hr⟩ := (h.third first (hq.result e z)).certify e z (by omega) (smallWord_valid v)
  refine ⟨fun i => if i = 0 then p else if i = 1 then q else r,?_⟩
  intro i
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact hr

variable {p : CallPlan}
theorem Chain.frame (h : Chain a key v p) (e : Loaded l a) (z : Environment a)
    (stack : p.physicalStack = slot a) (i : Fin 3) : StageFrame p i := by
  have r := (h i).locations e z
  have := (h i).size
  have := (h i).start
  constructor
  all_goals intro j hj; unfold onStack; rw [stack]
  · exact ⟨112+stageOffset p i+j,by omega,congrArg BitVec.toNat (r.dest j)⟩
  · exact ⟨160+j,by omega,congrArg BitVec.toNat (r.leaf j hj)⟩
  · exact ⟨144+j,by omega,congrArg BitVec.toNat (r.val j hj)⟩
  · exact ⟨152+j,by omega,congrArg BitVec.toNat (r.cap j hj)⟩
  · exact ⟨176+j,by omega,congrArg BitVec.toNat (r.cur j hj)⟩

theorem Chain.scratch (h : Chain a key v p) (e : Loaded l a) (z : Environment a)
    (stack : p.physicalStack = slot a) (i : Fin 3) : ScratchMap p i := by
  constructor
  · intro j _
    rw [((h i).locations e z).dest,scratchAddr,stack,Nat.add_assoc]
  · intro j hj
    simp only [scratchAddr,stack]
    exact (h i).free e z (112+j) (.inl (by omega))

end Quic.TPWrite.RISCV64
