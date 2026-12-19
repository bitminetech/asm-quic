import Proofs.QuicOnCRBaseline
import Expected.QuicOnCRRISCV64Machine
import Proofs.QuicOnCRRISCV64Enter
noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def rear (b : Buffers) : List Event :=
  [⟨b.entry+332,4,[(.write,b.output,8)]⟩,⟨b.entry+336,4,[]⟩,⟨b.entry+338,2,[]⟩]

theorem leave {v : Nat} (e : Loaded load a) (h : Here a load (.publish v) s) (hv : v < 2^64) :
    ∃ t, Runs a (rear a.b) s t ∧ Finished machine a t v := by
  have f := h.fixed
  have p : At (a := a) load s 332 := h.pc
  have out := e.geometry.answerCell
  have ok : canWrite a.b a.b.output 8 := ⟨by simp,e.geometry.outputAlign,out⟩
  have val : HasWord s 5 (BitVec.ofNat 64 v) := h.regs
  obtain ⟨r0,p1⟩ := one_store8 e p (by decide) (base := 12) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ a.b.output
    f.dst val 0 rfl (BitVec.add_zero _) ok e.geometry.outputAlign
  let u := storeStep load.actualEntry 332 s (a.physical a.b.output) 8
    ((BitVec.ofNat 64 v).setWidth (8*8))
  change At (a := a) load u 336 at p1
  obtain ⟨r1,p2⟩ := one_addi e p1 (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let w := regStep load.actualEntry 336 u 10 0
  change At (a := a) load w 338 at p2
  have ra : w.regs.get? .x1 = some (continuation load) :=
    (p2.frame.regs .x1 (by simp [duringCall,volatileReg,ScratchRegister])).symm.trans
      (e.returning.trans (congrArg some e.located.returning))
  obtain ⟨r2,pc,fr⟩ := one_return e p2 (by decide) ra rfl
  let t := jumpStep load.actualEntry 338 w (continuation load)
  have final : t.regs.get? .PC = some a.b.ret := pc.trans (congrArg some e.located.returning.symm)
  have status : HasWord w 10 0 := word_set (validReg _ (by decide)) _
  have zero : HasWord t 10 0 := status.jump
  change t.regs.get? .x10 = some (0 : Address) at zero
  have mem : bytes a t = written (original a) a.b.output (BitVec.ofNat 64 v) := by
    have store := store_bytes (s := stage load.actualEntry 332 s) (v := a.b.output)
      e (subvalid e.geometry.answer out) ok (BitVec.ofNat 64 v)
    change bytes a (patch (stage load.actualEntry 332 s) (a.physical a.b.output) 8
      ((BitVec.ofNat 64 v).setWidth 64)) = _
    rw [BitVec.setWidth_eq,store]
    have prev : bytes a (stage load.actualEntry 332 s) = original a :=
      bytes_mem_congr (t := a.initial) f.mem
    rw [prev]; rfl
  have addr : reg s .x12 = a.b.output := by
    have d : s.regs.get? .x12 = some a.b.output := f.dst
    simp [reg,d]
  refine ⟨t,?_,final,?_,?_,?_,final,fr.regs,fr.ram,fr.retains⟩
  · simpa only [observe,rear,e.entry,e.width,addr,List.cons_append,List.nil_append] using
      r0.append (r1.append r2)
  · change reg t .x10 = 0
    simp [reg,zero]
  · change readLE (bytes a t) a.b.output.toNat 8 = v
    rw [mem]
    exact writtenResult hv _ _
  · intro x away
    change bytes a t x.toNat = original a x.toNat
    rw [mem]
    unfold written Write.apply
    dsimp only
    rw [if_neg]
    exact away.1

end Quic.OnCR.RISCV64
