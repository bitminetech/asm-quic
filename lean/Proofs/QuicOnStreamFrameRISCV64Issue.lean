import Proofs.QuicOnStreamFrameRISCV64Choose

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

structure Looking (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  state : HasWord s 9 a.b.state
  output : HasWord s 20 a.b.output
  inputAddr : HasWord s 18 a.b.request
  payload : HasWord s 19 a.b.data
  offset : HasWord s 21 (first a.input)
  stop : HasWord s 22 (Registered.stop a.input)
  pc : s.regs.get? .PC = some a.b.peer.entry
  link : s.regs.get? .x1 = some a.b.peer.ret
  arg : HasWord s 10 a.b.state
  req : HasWord s 11 a.b.request
  dest : HasWord s 12 a.b.output
  initialized : Initialized s

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 62, 4, []⟩]

theorem issue (e : Loaded load a) (c : Prepared a s) (p : At (a := a) load s 60) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  have z := c.base
  have p24 := p
  have rhs24 : HasWord s 20 (a.b.output) := c.output
  obtain ⟨r24,p25⟩ := one_add e p24 (by decide) (lhs := 0) (rhs := 20) (dst := 12)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs24 rfl
  rw [show (0 : Address) + (a.b.output) = a.b.output from BitVec.zero_add _] at r24 p25
  let u25 := regStep load.actualEntry 60 s 12 (a.b.output)
  change At (a := a) load u25 62 at p25
  obtain ⟨run,atDest,frame,link⟩ := one_call e p25 (by decide) rfl (-430) rfl _
    (peer_target e) (peer_aligned e)
  let t := callStep load.actualEntry 62 a.b.peer.entry u25
  have sp : HasWord t 2 (frameBase (buffers a)) :=
    (z.sp.regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  refine ⟨t,?_,z.frame.mem frame rfl,z.view,z.spill,sp,
    (c.state.regKeep (by decide)).callKeep (by decide),
    (c.output.regKeep (by decide)).callKeep (by decide),
    (c.inputAddr.regKeep (by decide)).callKeep (by decide),
    (c.payload.regKeep (by decide)).callKeep (by decide),
    (c.offset.regKeep (by decide)).callKeep (by decide),
    (c.stop.regKeep (by decide)).callKeep (by decide),
    atDest,?_,(c.arg.regKeep (by decide)).callKeep (by decide),
    (c.req.regKeep (by decide)).callKeep (by decide),
    (word_set (n := 12) (validReg _ (by decide)) _).callKeep (by decide),?_⟩
  · have path := r24.append run
    simp only [observe,e.width,List.cons_append,List.nil_append] at path
    unfold issueLog
    rw [e.entry]
    exact path
  · rw [e.located.resume]; exact link
  · intro j hj
    have pc : j ≠ .PC := by rintro rfl; contradiction
    have np : j ≠ .nextPC := by rintro rfl; contradiction
    have ra : j ≠ .x1 := by rintro rfl; contradiction
    simp only [t,callStep,stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ np,
      read_put_other _ _ _ _ ra]
    have init : Initialized u25 := c.initialized.write
    exact init j hj

end Quic.OnStreamFrame.RISCV64
