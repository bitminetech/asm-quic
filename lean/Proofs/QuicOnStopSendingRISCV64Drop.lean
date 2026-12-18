import Proofs.QuicOnStopSendingRISCV64Put
import Proofs.QuicOnStopSendingBridge


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem drop_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 102 + sign_extend (m := 64) (-2262 : BitVec 21) = (buffers a).dropEntry := by
  have h := call_target e e.link.drop (-2160) (by decide +kernel)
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
  errorCode : HasWord s 19 (BitVec.ofNat 64 a.input.errorCode.val)
  pc : s.regs.get? .PC = some a.b.dropEntry
  link : s.regs.get? .x1 = some (a.b.dropResume .linuxRV)
  arg : HasWord s 10 a.b.state
  req : HasWord s 11 (a.b.output + 8)

def dropLog (p : Buffers) : List Event :=
  [⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 98, 4, []⟩,
   ⟨p.entry + 102, 4, []⟩]

theorem issueDrop (e : Loaded load a) (h : After a (bytes a s)) (k : Marked a s 96) :
    ∃ t, Runs a (dropLog (buffers a)) s t ∧ Dropping a t := by
  have c := k.base
  have pc := k.pc
  have p35 := c.atPC e (off := 96) pc
  have r35 := one_add e p35 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl k.state rfl
  let u36 := regStep load.actualEntry 96 s 10 (0 + a.b.state)
  have p36 : At (a := a) load u36 98 := r35.2
  have v36 : HasWord u36 10 (0 + a.b.state) := word_set (validReg _ (by decide)) _
  have r36 := one_addi e p36 (by decide) (src := 18) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (k.output.regKeep (by decide)) 8 rfl
  let u37 := regStep load.actualEntry 98 u36 11 (a.b.output + 8)
  have p37 : At (a := a) load u37 102 := r36.2
  have v37 : HasWord u37 11 (a.b.output + 8) := word_set (validReg _ (by decide)) _
  obtain ⟨run,atDest,frame,link⟩ := one_call e p37 (by decide) rfl (-2262) rfl _
    (drop_target e) (drop_aligned e)
  let t := callStep load.actualEntry 102 a.b.dropEntry u37
  have sp : HasWord t 2 (frameBase (buffers a)) := ((c.sp.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  have arg : HasWord u36 10 a.b.state := by
    have h : (0 : Address) + a.b.state = a.b.state := by bv_omega
    rw [h] at v36; exact v36
  refine ⟨t,?_,c.frame.mem frame rfl,h,c.spill,sp,
    ((k.state.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((k.output.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((k.errorCode.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    atDest,link,(arg.regKeep (by decide)).callKeep (by decide),v37.callKeep (by decide)⟩
  have path := (r35.1.append r36.1).append run
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  unfold dropLog
  rw [e.entry]
  exact path

end Quic.OnStopSending.RISCV64
