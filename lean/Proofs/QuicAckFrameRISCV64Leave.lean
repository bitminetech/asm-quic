import Proofs.QuicAckFrameRISCV64Answer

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

theorem leave (e : Loaded l a) (p249 : At (a := a) l s 616) (c : Core a s)
    (w : Address) (v : HasWord s 10 w) :
    ∃ t, Runs a (answerLog a.b ++ exitLog a.b) s t ∧
      Done 0 a (written (bytes a s) a.b.answer w) t := by
  have out : inside a.b.output a.b.answer 8 := by simp [inside,Buffers.output]
  have fit : a.b.answer.toNat + 8 ≤ 2^64 := e.geometry.output

  have ok : canWrite a.b a.b.answer 8 := ⟨by decide,e.geometry.answerAlign,.inl out⟩
  obtain ⟨r249,p250⟩ := one_store8 e p249 (by decide) (base := 20) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ c.answer v 0 rfl
    (BitVec.add_zero _) ok ok.2.1
  let u250 := storeStep l.actualEntry 616 s (a.physical a.b.answer) 8 (w.setWidth (8*8))
  change At (a := a) l u250 620 at p250
  obtain ⟨r250,p251⟩ := one_addi e p250 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (0) rfl
  let u251 := regStep l.actualEntry 620 u250 10 (0)
  change At (a := a) l u251 622 at p251
  have w250 : HasWord u251 10 (0) := word_set (validReg _ (by decide)) _
  have m251 : bytes a u251 = bytes a u250 := moveMem a u250 _ _ _ _
  have see249 : reg s .x20 = a.b.answer := by
    have eq : s.regs.get? .x20 = some (a.b.answer) := c.answer
    simp [reg,eq]
  have run := r249.append (r250)
  simp only [observe,see249,address] at run

  have mem := m251.trans (wordStore e s 616 ok fit w)
  have f : Framed a s := ⟨p249.frame,c.stable⟩
  have endFrame : Framed a u251 := f.word p251.frame ok mem
  have ep : Epilogue a (written (bytes a s) a.b.answer w) u251 :=
    ⟨endFrame,mem,by rw [mem];exact Saved.answer e c.saved w,
      by rw [frame_eq]; exact c.sp.storeKeep.regKeep (by decide)⟩
  obtain ⟨t,r,h,_⟩ := restore_exit e ep (by rw [e.entry]; exact p251.pc) w250
  refine ⟨t,Runs.append ?_ r,h⟩
  rw [answerLog,e.entry]
  exact run

end Quic.AckFrame.RISCV64
