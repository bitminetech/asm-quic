import Proofs.QuicAckFrameTag
import Proofs.QuicAckFrameRISCV64Limit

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

structure ToTag (a : Invocation) (x : Input) (s : RAMMachine) : Prop where
  cursor : Cursor a s 0 (selected x).length
  view : SamePacket a.b (original a) (bytes a s)
  address : HasWord s 10 (dest a.b x.start)
  tag : HasWord s 6 2
def counterLog (b : Buffers) : List Event :=
  [⟨b.entry + 70,fetchWidth (address b.entry 70) 70,[]⟩,
   ⟨b.entry + 74,fetchWidth (address b.entry 74) 74,[]⟩]

theorem toTag (e : Loaded l a) (p26 : At (a := a) l s 70) (q : Limited a x s) :
    ∃ t, Runs a (counterLog a.b) s t ∧ At (a := a) l t 76 ∧ ToTag a x t := by
  obtain ⟨r26,p27⟩ := one_add e p26 (by decide) (lhs := 9) (rhs := 5) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ q.core.state q.start rfl
  let u27 := regStep l.actualEntry 70 s 10 (dest a.b x.start)
  change At (a := a) l u27 74 at p27
  have w26 : HasWord u27 10 (dest a.b x.start) := word_set (validReg _ (by decide)) _
  have m27 : bytes a u27 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r27,p28⟩ := one_addi e p27 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (2) rfl
  let u28 := regStep l.actualEntry 74 u27 6 (2)
  change At (a := a) l u28 76 at p28
  have w27 : HasWord u28 6 (2) := word_set (validReg _ (by decide)) _
  have m28 : bytes a u28 = bytes a s := (moveMem a u27 _ _ _ _).trans m27
  have run := r26.append (r27)
  simp only [observe,address] at run

  refine ⟨u28,?_,p28,⟨⟨by rw [m28];exact q.core.saved,
      by rw [m28];exact q.core.stable,
      ((q.core.sp.regKeep (by decide)).regKeep (by decide)),
      ((q.core.state.regKeep (by decide)).regKeep (by decide)),
      ((q.core.request.regKeep (by decide)).regKeep (by decide)),
      ((q.core.answer.regKeep (by decide)).regKeep (by decide))⟩,((q.slot.regKeep (by decide)).regKeep (by decide)),((q.amount.regKeep (by decide)).regKeep (by decide))⟩,
    ?_,w26.regKeep (by decide),w27⟩
  · rw [counterLog,e.located.entry];exact run
  · rw [m28];exact q.view

theorem counterScope (e : Loaded l a) :
    Scoped .linuxRV a.b (counterLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold counterLog
  refine Scoped.cons (g.observed (d := 70) (w := (fetchWidth (address a.b.entry 70) 70)) (by rw [len];have := (fw 70).2; omega) (fw 70).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 74) (w := (fetchWidth (address a.b.entry 74) 74)) (by rw [len];have := (fw 74).2; omega) (fw 74).1 noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
