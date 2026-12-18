import Proofs.QuicRecordSentRISCV64CopySetup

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

set_option linter.unusedSimpArgs false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure CopyReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (placed a.b (original a) a.x.header) s
  flags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)
  amount : wordAt (bytes a s) (a.b.length .linuxRV) = BitVec.ofNat 64 a.x.refBytes
  pc : s.regs.get? .PC = some a.b.copy
  link : s.regs.get? .x1 = some (a.b.entry + 152)
  destination : HasWord s 10 (a.b.slot a.x + 24)
  source : HasWord s 11 (a.b.request + 48)
  size : HasWord s 12 (a.b.length .linuxRV)

def copyCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, []⟩]

theorem enter_copy (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.header) s)
    (flags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)) (amt : wordAt (bytes a s) (a.b.length .linuxRV) = BitVec.ofNat 64 a.x.refBytes)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 148))
    (state : HasWord s 10 (a.b.slot a.x + 24)) (handle : HasWord s 11 (a.b.request + 48))
    (size : HasWord s 12 (a.b.length .linuxRV)) :
    ∃ t, Runs a (copyCallLog a.b) s t ∧ CopyReady a t := by
  let t := callStep load.actualEntry 148 a.b.copy s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-35172) rfl _ (copy_target e) (copy_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.request.callKeep (by decide),c.conn.callKeep (by decide)⟩,
    flags.callKeep (by decide),amt,dest,link,state.callKeep (by decide),handle.callKeep (by decide),size.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [copyCallLog,e.located.entry]
  exact run

end Quic.RecordSent.RISCV64
