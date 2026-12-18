import Proofs.QuicOnStreamWriteRISCV64Payload

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def copyCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 154, 4, []⟩]

theorem copyCall_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (copyCallLog a.b) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure CopyReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (initArena a) s
  active : Active a s
  offset : HasWord s 19 (BitVec.ofNat 64 a.x.chunk)
  amount : wordAt (bytes a s) (a.b.request .linuxRV) = BitVec.ofNat 64 (a.x.count)
  pc : s.regs.get? .PC = some a.b.copy
  link : s.regs.get? .x1 = some (a.b.entry + 158)
  destination : HasWord s 10 (chunkPtr a.b a.x + 16)
  source : HasWord s 11 (a.b.event + 32)
  size : HasWord s 12 (a.b.request .linuxRV)

theorem enter_copy (e : Loaded load a) (c : Control a (initArena a) s) (act : Active a s)
    (offset : HasWord s 19 (BitVec.ofNat 64 a.x.chunk)) (amt : wordAt (bytes a s) (a.b.request .linuxRV) = BitVec.ofNat 64 (a.x.count))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 154))
    (destination : HasWord s 10 (chunkPtr a.b a.x + 16)) (source : HasWord s 11 (a.b.event + 32))
    (size : HasWord s 12 (a.b.request .linuxRV)) :
    ∃ t, Runs a (copyCallLog a.b) s t ∧ CopyReady a t := by
  let t := callStep load.actualEntry 154 a.b.copy s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-40138) rfl _ (copy_target e) (copy_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.event.callKeep (by decide)⟩,
    ⟨act.ptr.callKeep (by decide),act.count.callKeep (by decide)⟩,offset.callKeep (by decide),amt,
    dest,link,destination.callKeep (by decide),source.callKeep (by decide),size.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [copyCallLog,e.entry]
  exact run

theorem to_copy (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 128)) (live : Active a s)
    (value : HasWord s 10 (BitVec.ofNat 64 a.x.chunk)) (room : Space a.x) :
    ∃ t, Runs a (initLog a.b a.x ++ payloadLog a.b ++ copyCallLog a.b) s t ∧
      CopyReady a t := by
  obtain ⟨v,init,f,l,next,offset,ptr⟩ := init_chunk e c pc live value room
  obtain ⟨u,path,g,active,chunk,amt,site,dest,src,size⟩ := stage_payload e f l next offset ptr
  obtain ⟨t,call,ready⟩ := enter_copy e g active chunk amt site dest src size
  exact ⟨t,(init.append path).append call,ready⟩

end Quic.OnStreamWrite.RISCV64
