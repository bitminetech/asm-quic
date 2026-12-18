import Proofs.QuicFrameCloseRISCV64Exit
import Proofs.QuicFrameCloseMark
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def markLog (p : Buffers) : List Event :=
  [⟨p.entry + 58, 2, []⟩,
   ⟨p.entry + 60, 4, [(.write,p.state + 88,8)]⟩]

theorem mark (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 58)) :
    ∃ t, Runs a (markLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 64) ∧
      ∀ v, inside (a.b.stack .linuxRV) v 8 → wordAt (bytes a t) v = wordAt (bytes a s) v := by
  have hit := reasonCell e.geometry
  have p := c.atPC e (off := 58) pc
  let u := regStep load.actualEntry 58 s 5 2
  obtain ⟨first,next⟩ := one_addi e p (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  have p' : At (a := a) load u 60 := next
  have value : HasWord u 5 2 := word_set (validReg _ (by decide)) _
  have ptr : HasWord u 9 a.b.state := (c.state.regKeep (by decide))
  have align := reasonAligned e.geometry
  have ok : canWrite (buffers a) (a.b.state+88) 8 := ⟨.inr (.inr rfl),align,.inl hit⟩
  let t := storeStep load.actualEntry 60 u (a.physical (a.b.state+88)) 8 (2#64)
  have step := one_store8 e p' (by decide) (base := 9) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr value 88 rfl rfl ok align
  have p'' : At (a := a) load t 64 := step.2
  obtain ⟨f,store⟩ := store_at (s := u) (t := t) (w := 2) (off := 60) e (c.frame.mem p'.frame rfl) p''.frame ok rfl
  have dest : reg u .x9 = a.b.state := by
    have r : u.regs.get? .x9 = some a.b.state := ptr
    simp [reg,r]
  have run : Runs a (markLog (buffers a)) s t := by
    have path := first.append step.1
    unfold markLog
    rw [e.entry]
    simp only [observe,e.width,List.cons_append,List.nil_append,dest] at path
    exact path
  have pc' : t.regs.get? .PC = some (address (buffers a).entry 64) := by
    rw [e.entry]
    exact p''.pc
  have memory : (bytes a t) = marked a.b (bytes a s) := store
  refine ⟨t,run,⟨f,?_,?_,(c.sp.regKeep (by decide)).storeKeep,(c.state.regKeep (by decide)).storeKeep,(c.now.regKeep (by decide)).storeKeep,(c.request.regKeep (by decide)).storeKeep⟩,pc',?_⟩
  · rw [memory]; exact markView c.view
  · rw [memory]
    exact c.spill.keep (fun i hi => markStack e.geometry (save_cell e i hi).read)
  · rw [memory]
    exact fun _ h => markStack e.geometry h

end Quic.FrameClose.RISCV64
