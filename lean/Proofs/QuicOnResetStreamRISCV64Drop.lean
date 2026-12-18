import Proofs.QuicOnResetStreamRISCV64Put
import Proofs.QuicOnResetStreamWindow


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem drop_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 154 + sign_extend (m := 64) (-1994 : BitVec 21) = (buffers a).dropEntry := by
  have h := call_target e e.link.drop (-1840) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.drop.symm

theorem drop_aligned (e : Loaded load a) : a.b.dropEntry.toNat % 4 = 0 := by
  exact e.aligned (body .linuxRV a.b .drop) (List.getElem_mem _)

structure Dropping (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  after : After a (bytes a s)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  state : HasWord s 9 a.b.state
  output : HasWord s 18 a.b.output
  pc : s.regs.get? .PC = some a.b.dropEntry
  link : s.regs.get? .x1 = some (a.b.dropResume .linuxRV)
  arg : HasWord s 10 a.b.state
  req : HasWord s 11 (a.b.output + 8)

def dropLog (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 150, 4, []⟩,
   ⟨p.entry + 154, 4, []⟩]

theorem issueDrop (e : Loaded load a) (h : After a (bytes a s)) (k : Active a s 148) :
    ∃ t, Runs a (dropLog (buffers a)) s t ∧ Dropping a t := by
  have c := k.base
  have pc := k.pc
  have p48 := c.atPC e (off := 148) pc
  have r48 := one_add e p48 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl k.state rfl
  let u49 := regStep load.actualEntry 148 s 10 (0 + a.b.state)
  have p49 : At (a := a) load u49 150 := r48.2
  have v49 : HasWord u49 10 (0 + a.b.state) := word_set (validReg _ (by decide)) _
  have r49 := one_addi e p49 (by decide) (src := 18) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (k.output.regKeep (by decide)) 8 rfl
  let u50 := regStep load.actualEntry 150 u49 11 (a.b.output + 8)
  have p50 : At (a := a) load u50 154 := r49.2
  have v50 : HasWord u50 11 (a.b.output + 8) := word_set (validReg _ (by decide)) _
  obtain ⟨run,atDest,frame,link⟩ := one_call e p50 (by decide) rfl (-1994) rfl _
    (drop_target e) (drop_aligned e)
  let t := callStep load.actualEntry 154 a.b.dropEntry u50
  have sp : HasWord t 2 (frameBase (buffers a)) := ((c.sp.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  have arg : HasWord u49 10 a.b.state := by
    have h : (0 : Address) + a.b.state = a.b.state := by bv_omega
    rw [h] at v49; exact v49
  refine ⟨t,?_,c.frame.mem frame rfl,h,c.spill,sp,
    ((k.state.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((k.output.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    atDest,link,(arg.regKeep (by decide)).callKeep (by decide),v50.callKeep (by decide)⟩
  have path := (r48.1.append r49.1).append run
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  unfold dropLog
  rw [e.entry]
  exact path

end Quic.OnResetStream.RISCV64
