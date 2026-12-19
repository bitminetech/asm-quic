import Proofs.QuicAckFrameRISCV64EntryScope

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

structure Measured (a : Invocation) (x : Input) (s : RAMMachine) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes a s)
  slot : HasWord s 19 (rangeAt a.b 0)
  start : HasWord s 5 (BitVec.ofNat 64 x.start)
  values : HasWord s 21 (BitVec.ofNat 64 x.rest.length)
  capacity : HasWord s 6 (BitVec.ofNat 64 (available x))
def countLog (b : Buffers) : List Event :=
  [⟨b.entry + 52,fetchWidth (address b.entry 52) 52,[(.read,b.space+72,8)]⟩,
   ⟨b.entry + 56,fetchWidth (address b.entry 56) 56,[]⟩,
   ⟨b.entry + 58,fetchWidth (address b.entry 58) 58,[]⟩,
   ⟨b.entry + 60,fetchWidth (address b.entry 60) 60,[]⟩]

theorem count (e : Loaded l a) (h : Inputs a.b (original a) x) (q : Tested a x s)
    (p20 : At (a := a) l s 52) (ok : 40 ≤ room x) :
    ∃ t, Runs a (countLog a.b) s t ∧ At (a := a) l t 64 ∧ Measured a x t := by
  have w := h.countWord e.geometry q.core.stable
  have sub : BitVec.ofNat 64 (x.rest.length+1) - 1 = BitVec.ofNat 64 x.rest.length := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)

  have dec : BitVec.ofNat 64 (x.rest.length+1) + sign_extend (m := 64) (-1 : BitVec 12) =
      BitVec.ofNat 64 x.rest.length := by rw [byteBack,sub]
  have cut : BitVec.ofNat 64 (room x) + sign_extend (m := 64) (-32 : BitVec 12) =
      BitVec.ofNat 64 (room x) - 32 := by rw [BitVec.sub_eq_add_neg];rfl
  have shift : (BitVec.ofNat 64 (room x) - 32) >>> (4 : BitVec 6).toNat = BitVec.ofNat 64 (available x) :=
    availableValue ok
  obtain ⟨r20,p21⟩ := one_load8 e p20 (by decide) (src := 10) (dst := 21)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ q.space (72) rfl (a.b.space+72) rfl
    ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load20 := (mappedWord w.fit (s := s) rfl).trans w.value
  rw [load20] at r20 p21
  let u21 := regStep l.actualEntry 52 s 21 (BitVec.ofNat 64 (x.rest.length+1))
  change At (a := a) l u21 56 at p21
  have w20 : HasWord u21 21 (BitVec.ofNat 64 (x.rest.length+1)) := word_set (validReg _ (by decide)) _
  have m21 : bytes a u21 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r21,p22⟩ := one_addi e p21 (by decide) (src := 21) (dst := 21)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ w20 (-1) rfl
  rw [dec] at r21 p22
  let u22 := regStep l.actualEntry 56 u21 21 (BitVec.ofNat 64 x.rest.length)
  change At (a := a) l u22 58 at p22
  have w21 : HasWord u22 21 (BitVec.ofNat 64 x.rest.length) := word_set (validReg _ (by decide)) _
  have m22 : bytes a u22 = bytes a s := (moveMem a u21 _ _ _ _).trans m21
  obtain ⟨r22,p23⟩ := one_addi e p22 (by decide) (src := 6) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((q.roomEq.regKeep (by decide)).regKeep (by decide)) (-32) rfl
  rw [cut] at r22 p23
  let u23 := regStep l.actualEntry 58 u22 6 (BitVec.ofNat 64 (room x) - 32)
  change At (a := a) l u23 60 at p23
  have w22 : HasWord u23 6 (BitVec.ofNat 64 (room x) - 32) := word_set (validReg _ (by decide)) _
  have m23 : bytes a u23 = bytes a s := (moveMem a u22 _ _ _ _).trans m22
  obtain ⟨r23,p24⟩ := one_srli e p23 (by decide) (src := 6) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ w22 (4) rfl
  rw [shift] at r23 p24
  let u24 := regStep l.actualEntry 60 u23 6 (BitVec.ofNat 64 (available x))
  change At (a := a) l u24 64 at p24
  have w23 : HasWord u24 6 (BitVec.ofNat 64 (available x)) := word_set (validReg _ (by decide)) _
  have m24 : bytes a u24 = bytes a s := (moveMem a u23 _ _ _ _).trans m23
  have run := r20.append (r21.append (r22.append (r23)))
  simp only [observe,reg10 q.space,address] at run
  refine ⟨u24,?_,p24,⟨by rw [m24];exact q.core.saved,
      by rw [m24];exact q.core.stable,
      ((((q.core.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      ((((q.core.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      ((((q.core.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      ((((q.core.answer.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,
    ?_,((((q.slot.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),((((q.start.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    ((w21.regKeep (by decide)).regKeep (by decide)),w23⟩
  · rw [countLog,e.located.entry];exact run
  · rw [m24];exact q.view

theorem countScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped .linuxRV a.b (countLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold countLog
  refine Scoped.cons (g.observed (d := 52) (w := (fetchWidth (address a.b.entry 52) 52)) (by rw [len];have := (fw 52).2; omega) (fw 52).1 (singleAccess ((h.countWord e.geometry (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 56) (w := (fetchWidth (address a.b.entry 56) 56)) (by rw [len];have := (fw 56).2; omega) (fw 56).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 58) (w := (fetchWidth (address a.b.entry 58) 58)) (by rw [len];have := (fw 58).2; omega) (fw 58).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 60) (w := (fetchWidth (address a.b.entry 60) 60)) (by rw [len];have := (fw 60).2; omega) (fw 60).1 noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
