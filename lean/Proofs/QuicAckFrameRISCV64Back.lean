import Proofs.QuicAckFrameRISCV64Guard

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

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}
def backLog (b : Buffers) : List Event :=
  [⟨b.entry + 606,fetchWidth (address b.entry 606) 606,[]⟩,
   ⟨b.entry + 608,fetchWidth (address b.entry 608) 608,[]⟩]

theorem backStep (e : Loaded l a) (p244 : At (a := a) l s 606) (q : Accum a x i (n+1) bs s) :
    ∃ t, Runs a (backLog a.b) s t ∧ At (a := a) l t 432 ∧ Accum a x i n bs t := by
  have dec : BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)

  have step : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (-1 : BitVec 12) = BitVec.ofNat 64 n := by
    rw [byteBack,dec]
  obtain ⟨r244,p245⟩ := one_addi e p244 (by decide) (src := 21) (dst := 21)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ q.cursor.left (-1) rfl
  rw [step] at r244 p245
  let u245 := regStep l.actualEntry 606 s 21 (BitVec.ofNat 64 n)
  change At (a := a) l u245 608 at p245
  have w244 : HasWord u245 21 (BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have m245 : bytes a u245 = bytes a s := moveMem a s _ _ _ _

  obtain ⟨r245,p246⟩ := one_jal e p245 (dest := 432) (by decide) (-176) rfl
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have mem := (jumpMem a u245 l.actualEntry 608 (address l.actualEntry 432)).trans m245
  rw [backLog,e.located.entry]
  refine ⟨_,r244.append r245,p246,⟨⟨?_,?_,
    (q.cursor.sp.regKeep (by decide)).jump,
        (q.cursor.state.regKeep (by decide)).jump,
        (q.cursor.request.regKeep (by decide)).jump,
        (q.cursor.answer.regKeep (by decide)).jump⟩,
    (q.cursor.slot.regKeep (by decide)).jump,w244.jump⟩,?_,(q.next.regKeep (by decide)).jump⟩
  · rw [mem];exact q.cursor.saved
  · rw [mem];exact q.cursor.stable
  · rw [mem];exact q.pkt

theorem backScope (e : Loaded l a) :
    Scoped .linuxRV a.b (backLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold backLog
  refine Scoped.cons (g.observed (d := 606) (w := (fetchWidth (address a.b.entry 606) 606)) (by rw [len];have := (fw 606).2; omega) (fw 606).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 608) (w := (fetchWidth (address a.b.entry 608) 608)) (by rw [len];have := (fw 608).2; omega) (fw 608).1 noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
