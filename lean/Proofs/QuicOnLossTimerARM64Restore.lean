import Proofs.QuicOnLossTimerARM64TimerWalk
import Expected.QuicOnLossTimerARM64ABI

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Epilogue (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View a.b (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28
  sp : s.sp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Done (code : Address) (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View a.b (bytes s.mem) m
  pc : s.pc = (buffers a).ret
  status : (reg s 0) = code
  abi : restores a s

theorem restore_word (e : Loaded load a) (c : Epilogue a m s)
    (i : Nat) (hi : i < (saved a).length) (v : Address)
    (eq : v = saveBase (buffers a) + BitVec.ofNat 64 (8*i)) :
    s.mem.canRead v 8 = true ∧ s.mem.read64 v = (saved a)[i]! := by
  rw [eq]
  have ok := (save_cell e i hi).read
  exact ⟨Framed.read e c.frame _ _ (.inr (.inr ok)),
    (read_word _ _ (subvalid e.geometry.stack ok)).trans (c.spill i hi)⟩

theorem restored {code : Address} {r : State} (e : Loaded load a) (c : Epilogue a m s)
    (memory : r.mem = s.mem) (live : r.status = s.status)
    (pc : r.pc = (buffers a).ret) (status : reg r 0 = code) (stack : r.sp = (buffers a).sp)
    (v : r.vregs = s.vregs)
    (regs : ∀ j : BitVec 5, 18 ≤ j.toNat → r.readReg64 (.gpr j) = a.initial.readReg64 (.gpr j)) :
    Done code a m r := by
  have f : Framed a r := by unfold Framed; rw [memory]; exact c.frame
  exact ⟨f,by rw [memory]; exact c.view,pc,status,pc,by rw [e.stack];exact stack,live.trans c.live,
    v.trans c.vector,regs,MemoryFrame.perm f⟩

end Quic.OnLossTimer.ARM64
