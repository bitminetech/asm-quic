import Proofs.QuicFrameStreamPublish
import Proofs.QuicFrameStreamRISCV64Resumed

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 190, 4, [(.write, p.output + 8, 8)]⟩,
   ⟨p.entry + 194, 2, []⟩]

theorem publishResult (e : Loaded load a) {h : Header} {o : Owned a.input} (d : Resumed a h s)
    (ok : decoded a.input = some h) (answer : Answer o (bytes a s)) :
    ∃ t, Runs a (publishLog a.b) s t ∧ Epilogue a (bytes a t) t ∧
      At (a := a) load t 198 ∧ HasWord t 10 0 ∧ Published o (bytes a t) := by
  have c := d.base
  have g := e.geometry
  have words := publishWords g ok answer
  have sp := publishSaved g (fun i hi => (save_cell e i hi).read) c.spill h
  have p : At (a := a) load s 190 := c.atPC e d.pc
  let dest := a.b.output + 8
  have align : dest.toNat % 8 = 0 := g.answerWords.2.2.2
  have write : canWrite a.b dest 8 := ⟨by decide,align,.inl g.answerWords.2.1⟩
  obtain ⟨r66,pu⟩ := one_store8 e p (by decide) (base := 19) (src := 21)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ dest d.output d.next 8 rfl rfl write align
  let u := storeStep load.actualEntry 190 s (a.physical dest) 8
    ((BitVec.ofNat 64 h.next).setWidth (8*8))
  change At (a := a) load u 194 at pu
  obtain ⟨frame,mem⟩ := store_at e c.frame pu.frame write (off := 190) (w := BitVec.ofNat 64 h.next) rfl
  change bytes a u = publish a.b h (bytes a s) at mem
  rw [← mem] at words sp
  obtain ⟨r67,pt⟩ := one_jal e pu (by decide) (dest := 198) 4 rfl (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,⟨frame.mem pt.frame rfl,fun _ _ => rfl,sp,c.sp.storeKeep.jump⟩,pt,
    d.status.storeKeep.jump,words⟩
  have run := r66.append r67
  have out : reg s .x19 = a.b.output := by
    have y : s.regs.get? .x19 = some a.b.output := d.output
    simp [reg,y]
  simp only [observe,e.width,out,List.cons_append,List.nil_append] at run
  unfold publishLog
  rw [e.entry]
  exact run

end Quic.FrameStream.RISCV64
