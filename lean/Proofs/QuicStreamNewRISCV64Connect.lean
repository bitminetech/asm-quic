import Proofs.QuicStreamNewRISCV64Push
import Proofs.QuicStreamNewProgress

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 32) ∧ HasWord t 8 (buffers a).offset := by
  have p14 : At (a := a) load s 28 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have state : HasWord s 10 (buffers a).state := by
    change s.regs.get? .x10 = some (reg a.initial .x10)
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e _ (by decide)
  have arg : HasWord s 11 (buffers a).offset := by
    change s.regs.get? .x11 = some (reg a.initial .x11)
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e _ (by decide)
  have r14 := one_add e p14 (by decide) (lhs := 0) (rhs := 10) (dst := 25)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0#64 _ rfl state rfl
  dsimp only at r14
  rw [BitVec.zero_add] at r14
  let u15 := regStep load.actualEntry 28 s 25 (buffers a).state
  have p15 : At (a := a) load u15 30 := r14.2
  have a15 : HasWord u15 11 (buffers a).offset := arg.regKeep (by decide)
  have st15 : HasWord u15 25 (buffers a).state := word_set (validReg _ (by decide)) _

  have r15 := one_add e p15 (by decide) (lhs := 0) (rhs := 11) (dst := 8)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0#64 _ rfl a15 rfl
  dsimp only at r15
  rw [BitVec.zero_add] at r15
  let u16 := regStep load.actualEntry 30 u15 8 (buffers a).offset
  have p16 : At (a := a) load u16 32 := r15.2
  obtain ⟨view,spill⟩ := c.saving.done
  have sp15 : HasWord u15 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  refine ⟨u16,?_,⟨c.frame.mem p16.frame rfl,view,spill,sp15.regKeep (by decide),
    st15.regKeep (by decide)⟩,by rw [e.entry]; exact p16.pc,word_set (validReg _ (by decide)) _⟩
  have run := r14.1.append r15.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  rw [connectLog,e.entry]
  exact run

end Quic.StreamNew.RISCV64
