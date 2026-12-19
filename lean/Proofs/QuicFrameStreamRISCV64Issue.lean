import Proofs.QuicFrameStreamRISCV64Call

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

structure Looking (a : Invocation) (h : Header) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  pc : s.regs.get? .PC = some a.b.inner.entry
  link : s.regs.get? .x1 = some a.b.inner.ret
  words : Records .linuxRV a.b (bytes a s) (argsWords a.input.q h)
  answer : decoded a.input = some h
  output : HasWord s 19 (a.b.output)
  arg : HasWord s 10 (a.b.state)
  req : HasWord s 11 (a.b.inner.request)
  payload : HasWord s 12 ((a.b.receiver h).data)
  dest : HasWord s 13 (a.b.output)
  next : HasWord s 21 (BitVec.ofNat 64 h.next)
  init : Initialized s

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 186, 4, []⟩]

theorem issue (e : Loaded load a) {h : Header} (c : Marshalled a h s) (p : At (a := a) load s 186) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a h t := by
  have z := c.base
  obtain ⟨run,atDest,frame,link⟩ := one_call e p (by decide) rfl (-9114) rfl _
    (receiver_target e) (receiver_aligned e)
  let t := callStep load.actualEntry 186 a.b.inner.entry s
  have sp : HasWord t 2 (frameBase (buffers a)) := z.sp.callKeep (by decide)
  rw [child_stack a] at sp
  refine ⟨t,?_,z.frame.mem frame rfl,z.view,z.spill,sp,atDest,?_,c.words,c.answer,
    c.output.callKeep (by decide),c.arg.callKeep (by decide),c.req.callKeep (by decide),
    c.payload.callKeep (by decide),c.dest.callKeep (by decide),c.next.callKeep (by decide),?_⟩
  · simp only [observe,e.width] at run
    unfold issueLog
    rw [e.entry]
    exact run
  · rw [e.geometry.receiverReturn]; exact link
  · intro j hj
    have pc : j ≠ .PC := by rintro rfl; contradiction
    have np : j ≠ .nextPC := by rintro rfl; contradiction
    have ra : j ≠ .x1 := by rintro rfl; contradiction
    simp only [t,callStep,stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ np,
      read_put_other _ _ _ _ ra]
    exact c.init j hj

end Quic.FrameStream.RISCV64
