import Proofs.QuicRecordSentRISCV64Call

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

abbrev Held := fun (a : Invocation) => Control a

structure RecordReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (original a) s
  pc : s.regs.get? .PC = some a.b.record
  link : s.regs.get? .x1 = some (a.b.entry + 56)
  connection : HasWord s 10 (a.b.conn a.x)
  index : HasWord s 11 (a.b.conn a.x + 2216)
  output : HasWord s 12 (frameBase a.b + 112)

def recordLog (p : Buffers) : List Event :=
  [⟨p.entry + 52, 4, []⟩]

theorem enter_record (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 52))
    (state : HasWord s 10 (a.b.conn a.x)) (handle : HasWord s 11 (a.b.conn a.x + 2216))
    (output : HasWord s 12 (frameBase a.b + 112)) :
    ∃ t, Runs a (recordLog a.b) s t ∧ RecordReady a t := by
  let t := callStep load.actualEntry 52 a.b.record s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-100) rfl _ (record_target e) (record_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.request.callKeep (by decide),c.conn.callKeep (by decide)⟩,
    dest,link,state.callKeep (by decide),handle.callKeep (by decide),output.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [recordLog,e.located.entry]
  exact run

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ recordLog b

theorem to_record (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ RecordReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_record e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.RecordSent.RISCV64
