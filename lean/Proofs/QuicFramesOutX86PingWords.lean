import Proofs.QuicFramesOutX86PingRoom
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Cpu}


theorem pingBits (flags mask : UInt64) :
    flags.toBitVec &&& mask.toBitVec = 0 ↔ flags &&& mask = 0 := by
  exact UInt64.toBitVec_inj

def loadPacketLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+1117,4,[(.read,cell os.profile b 0,8)]⟩]

theorem loadPacketScope (e : Loaded l a) : Scoped os.profile a.b (loadPacketLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1117)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

def packetTestLog (os : OS) (b : Buffers) := loadPacketLog os b ++ elicitingTestLog b

theorem packetTest (e : Loaded l a) (h : Live a s 1117 q) :
    ∃ t, Path engine os.profile a.b (packetTestLog os a.b) s t ∧
      Scoped os.profile a.b (packetTestLog os a.b) ∧
      Live a t (if q.app.gate.packetFlags &&& 2 ≠ 0 then 1238 else 1131) q := by
  have g := e.geometry
  obtain ⟨active,m,bank,dv⟩ := h
  have value : s.mem.readSize .q (a.b.packet+40) = q.app.gate.packetFlags.toBitVec :=
    (read_word _ _ (subvalid g.record g.packetFlagsRange)).trans
      ((sameWord g.record g.packetFlagsRange (fun _ => bank.record g)).trans dv.packetFlags)
  have ptr := packetWord bank g (by simp [dataSlots]) active.sp
  let u := inst1117 s
  have step := at_inst1117 e active.frame active.live active.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at step
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rsp,8)]⟩] s u at step
  rw [active.pc,active.sp] at step
  have loc : a.b.fp os.profile = cell os.profile a.b 0 := by simp [cell]
  rw [loc] at step
  have pc : u.rip = a.b.entry + 1121 := by
    change s.rip+4 = _
    rw [active.pc,BitVec.add_assoc];rfl
  have hu : Active a u 1121 q.app.wire.length := ⟨active.frame,pc,active.sp,active.arena,active.sprec,active.space,active.connection,active.cursor,active.limit,active.live,active.direction,active.ambient⟩
  rw [show s.regs.rsp+0 = s.regs.rsp by simp] at ptr
  obtain ⟨t,path,same,next⟩ := elicitingTest e hu ptr value
  refine ⟨t,step.append path,(loadPacketScope e).append (elicitingTestScope e),?_,m,?_,dv⟩
  · have eq := pingBits q.app.gate.packetFlags 2
    change q.app.gate.packetFlags.toBitVec &&& 2 = 0 ↔ _ at eq
    simpa only [ne_eq,eq] using next
  · rw [same];exact bank

theorem probeTestLive (e : Loaded l a) (h : Live a s 1131 q) :
    ∃ t, Path engine os.profile a.b (probeTestLog a.b) s t ∧
      Live a t (if q.app.gate.spaceFlags &&& 8 ≠ 0 then 1156 else 1140) q := by
  have value : s.mem.readSize .q (a.b.sprec) = q.app.gate.spaceFlags.toBitVec := by
    obtain ⟨_,m,bank,dv⟩ := h
    exact (read_word _ _ (subvalid e.geometry.state (ackRange e.geometry).1)).trans
      ((bank.arenaWord e.geometry (ackRange e.geometry).1).trans dv.spaceFlags)
  obtain ⟨t,path,same,next⟩ := probeTest e h.1 value
  refine ⟨t,path,h.advance same ?_⟩
  have eq := pingBits q.app.gate.spaceFlags 8
  change q.app.gate.spaceFlags.toBitVec &&& 8 = 0 ↔ _ at eq
  simpa only [ne_eq,eq] using next

theorem pingPendingLive (e : Loaded l a) (h : Live a s 1146 q) :
    ∃ t, Path engine os.profile a.b (pingPendingLog a.b) s t ∧
      Live a t (if q.app.flags &&& 8192 = 0 then 1242 else 1156) q := by
  have value : s.mem.readSize .q (a.b.connection+72) = q.app.flags.toBitVec := by
    obtain ⟨_,m,bank,dv⟩ := h
    exact (read_word _ _ (subvalid e.geometry.state (flagRange e.geometry).1)).trans
      ((bank.arenaWord e.geometry (flagRange e.geometry).1).trans dv.flags)
  obtain ⟨t,path,same,next⟩ := pingPending e h.1 value
  refine ⟨t,path,h.advance same ?_⟩
  have eq := pingBits q.app.flags 8192
  change q.app.flags.toBitVec &&& 8192 = 0 ↔ _ at eq
  simpa only [ne_eq,eq] using next

end Quic.FramesOut.X86_64
