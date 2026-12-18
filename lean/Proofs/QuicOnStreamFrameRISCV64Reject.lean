import Proofs.QuicOnStreamFrameReject
import Proofs.QuicOnStreamFrameRISCV64Finish

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def rejectLog (p : Buffers) : List Event :=
  [⟨p.entry + 170, 2, []⟩,
   ⟨p.entry + 172, 4, [(.write, p.output, 8)]⟩,
   ⟨p.entry + 176, 4, [(.write, p.output + 8, 8)]⟩]

theorem reject (e : Loaded load a) (k : Prepared a s) (p : At (a := a) load s 170)
    (o : Owned a.input) (large : ¬ a.input.size.stop < StreamRead.streamLimit) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Exiting a t ∧ Published o (bytes a t) := by
  have c := k.base
  have g := e.geometry
  have words := rejectWords o g large c.view
  have sp := rejectSaved g (fun i hi => (save_cell e i hi).read) c.spill

  obtain ⟨r60,p61⟩ := one_addi e p (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 3 rfl
  let u := regStep load.actualEntry 170 s 5 3
  change At (a := a) load u 172 at p61
  have dst : HasWord u 20 a.b.output := k.output.regKeep (by decide)
  have code : HasWord u 5 3 := word_set (validReg _ (by decide)) _
  have lo : canWrite a.b a.b.output 8 := ⟨by decide,g.outputAlign,.inl g.answerWords.1⟩
  have hi : canWrite a.b (a.b.output+8) 8 := ⟨by decide,g.answerWords.2.2.2,.inl g.answerWords.2.1⟩
  obtain ⟨r61,p62⟩ := one_store8 e p61 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ dst code 0 rfl
    (BitVec.add_zero _) lo g.outputAlign
  let v := storeStep load.actualEntry 172 u (a.physical a.b.output) 8 3
  change At (a := a) load v 176 at p62
  have dst' : HasWord v 20 a.b.output := dst.storeKeep
  obtain ⟨r62,p63⟩ := one_store8 e p62 (by decide) (base := 20) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 _ dst' rfl 8 rfl rfl hi g.answerWords.2.2.2
  let t := storeStep load.actualEntry 176 v (a.physical (a.b.output+8)) 8 0
  change At (a := a) load t 180 at p63
  obtain ⟨fv,m⟩ := store_at e (c.frame.mem p61.frame rfl) p62.frame lo (off := 172) (w := 3) rfl
  obtain ⟨ft,n⟩ := store_at e fv p63.frame hi (off := 176) (w := 0) rfl
  have eq : bytes a t = rejected a.b (bytes a s) := by rw [n,m]; rfl
  rw [← eq] at sp words
  refine ⟨t,?_,⟨⟨ft,fun _ _ => rfl,sp,(c.sp.regKeep (by decide)).storeKeep.storeKeep⟩,?_⟩,words⟩
  · have path := r60.append (r61.append r62)
    have reg1 : reg u .x20 = a.b.output := by
      have h : u.regs.get? .x20 = some a.b.output := dst
      simp [reg,h]
    have reg2 : reg v .x20 = a.b.output := by
      have h : v.regs.get? .x20 = some a.b.output := dst'
      simp [reg,h]
    simp only [observe,e.width,List.cons_append,List.nil_append,reg1,reg2,
      show ∀ x : Address, x + 0 = x from fun x => BitVec.add_zero x] at path
    unfold rejectLog
    rw [e.located.entry]; exact path
  · rw [e.entry]; exact p63.pc

end Quic.OnStreamFrame.RISCV64
