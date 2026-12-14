import Proofs.QuicCvPutRISCV64Memory
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)


def Trail (l : Load .linuxRV) (s : Guest) (es : List Access) (i : Nat)
    (role value : Address) (bs : List UInt8) : Prop :=
  ∃ t : RAMMachine, Executes es s.machine t ∧ MachineFrame s t ∧
    t.regs.get? .PC = some (address l.actualEntry i) ∧
    t.regs.get? .x10 = some role ∧
    t.regs.get? .x11 = some (key l s).hash ∧
    t.regs.get? .x12 = some (key l s).output ∧
    t.regs.get? .x5 = some value ∧
    Writes (atOffset (key l s).output 8) bs (liveByte s s.machine) (liveByte s t)

variable {l : Load .linuxRV} {s : Guest} {es : List Access} {i : Nat}
  {a old : Address} {bs : List UInt8}

theorem Trail.seed (h : Trail l s es i a old bs) (e : Loaded l s)
    {v : Address} (row : Seed i v) :
    Trail l s (es ++ [event l.actualEntry i]) (i+4) a v bs := by
  obtain ⟨t,pre,f,pc,x,y,z,r5,w⟩ := h
  have step := stepSeed e row f.1 pc
  refine ⟨_,pre.append step,f.advance _ _ _ (by simp [ScratchRegister]),atAdvance _ _ _ _,
    ?_,?_,?_,?_,w⟩ <;> simp [advance,read_put_other,read_put,x,y,z]

theorem Trail.update (h : Trail l s es i a old bs) (e : Loaded l s)
    {v : Address} (row : Update i old v) :
    Trail l s (es ++ [event l.actualEntry i]) (i+4) a v bs := by
  obtain ⟨t,pre,f,pc,x,y,z,r5,w⟩ := h
  have step := stepUpdate e row f.1 pc r5
  refine ⟨_,pre.append step,f.advance _ _ _ (by simp [ScratchRegister]),atAdvance _ _ _ _,
    ?_,?_,?_,?_,w⟩ <;> simp [advance,read_put_other,read_put,x,y,z]

theorem Trail.skip (h : Trail l s es 160 a old bs) (e : Loaded l s) :
    Trail l s (es ++ [event l.actualEntry 160]) 192 a old bs := by
  obtain ⟨t,pre,f,pc,x,y,z,r5,w⟩ := h
  refine ⟨_,pre.append (skipClient e f.1 pc),f.pcs _,atSetPCs _ _,
    ?_,?_,?_,?_,w⟩ <;> simp [setPCs,read_put_other,x,y,z,r5]

theorem Trail.word (h : Trail l s es i a old bs) (e : Loaded l s)
    (ok : requiredSize ≤ (key l s).capacity)
    {j imm} (row : WordAt i j imm) (off : 8 + bs.length = j) :
    Trail l s (es ++ [writeAt l.actualEntry i (atOffset (key l s).output j) 8])
      (i+4) a old (bs ++ octets old 8) := by
  obtain ⟨t,pre,f,pc,x,y,z,r5,w⟩ := h
  have step := stepStoreWord e row old ok f.1 pc z r5
  obtain ⟨fr,out⟩ := MachineFrame.storeWord e f ok row old (address l.actualEntry (i+4))
  have bound : j ≤ 112 := by cases row <;> decide
  have cat := w.cat out (by rw [offset_add,off]) (by simp [octets]; omega)
  refine ⟨_,pre.append step,fr,read_put _ _ _,?_,?_,?_,?_,cat⟩
  all_goals
    change (setPCs t (address l.actualEntry (i+4))).regs.get? _ = _
    simp [setPCs,read_put_other,x,y,z,r5]

theorem Trail.separator (h : Trail l s es 272 a 121 bs) (e : Loaded l s)
    (ok : requiredSize ≤ (key l s).capacity) (off : bs.length = 112) :
    Trail l s (es ++ [writeAt l.actualEntry 272 (atOffset (key l s).output 120) 1,
      writeAt l.actualEntry 276 (atOffset (key l s).output 121) 1]) 280 a 121 (bs ++ [121,0]) := by
  obtain ⟨t,pre,f,pc,x,y,z,r5,w⟩ := h
  let b := l.actualEntry
  let d := (key l s).output
  let u := byteStore s t (atOffset d 120) 121 (address b 276)
  have step := stepStoreByte e .endText ok (j := 120) (by unfold ByteStore; decide) f.1 pc d 121 z (runX5 r5) rfl
  obtain ⟨fu,o⟩ := MachineFrame.storeByte e f ok 120 (by unfold ByteStore; decide) 121 (address b 276)
  have ptr : u.regs.get? .x12 = some d := by
    change (setPCs t (address b 276)).regs.get? .x12 = some d
    simp [setPCs,read_put_other,z,d]
  have step' := stepStoreByte e .zero ok (j := 121) (by unfold ByteStore; decide) fu.1 (read_put _ _ _) d 0 ptr (runZero _) rfl
  obtain ⟨fv,o'⟩ := MachineFrame.storeByte e fu ok 121 (by unfold ByteStore; decide) 0 (address b 280)
  have pair := o.cat o' (by rw [offset_add]; rfl) (by decide)
  have cat := w.cat pair (by rw [offset_add,off]) (by rw [off]; decide)
  refine ⟨_,pre.append (step.append step'),fv,read_put _ _ _,?_,?_,?_,?_,cat⟩
  all_goals
    change (setPCs (setPCs t (address b 276)) (address b 280)).regs.get? _ = _
    simp [setPCs,read_put_other,x,y,z,r5]

end Quic.CvPut.RISCV64
