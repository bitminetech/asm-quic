import Proofs.QuicOnStreamWriteARM64Reject
import Expected.QuicOnStreamWriteARM64Machine

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

theorem Restorable.atPC (c : Restorable a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Done (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  pc : s.pc = (buffers a).ret
  status : (machine os).status s = OnStreamWrite.status
  abi : (machine os).abi a s

theorem restore_word (e : Loaded load a) (c : Restorable a m s)
    (i : Nat) (hi : i < (saved a).length) (v : Address)
    (eq : v = saveBase (buffers a) + BitVec.ofNat 64 (8*i)) :
    s.mem.canRead v 8 = true ∧ s.mem.read64 v = (saved a)[i]! := by
  rw [eq]
  have ok := (save_cell e i hi).read
  exact ⟨Framed.read e c.frame _ _ (.inr (.inr ok)),
    (read_word _ _ (subvalid e.geometry.stack ok)).trans (c.spill i hi)⟩

theorem restored {r : State} (e : Loaded load a) (c : Restorable a m s)
    (memory : r.mem = s.mem) (live : r.status = s.status)
    (pc : r.pc = (buffers a).ret) (status : reg r 0 = OnStreamWrite.status) (stack : r.sp = (buffers a).sp)
    (v : r.vregs = s.vregs) (th : r.tpidrEl0 = s.tpidrEl0) (fp : r.fpsr = s.fpsr)
    (regs : ∀ j : BitVec 5, 18 ≤ j.toNat → r.regs.read j = a.initial.regs.read j) :
    Done a m r := by
  have f : Framed a r := by unfold Framed; rw [memory]; exact c.frame
  exact ⟨f,by rw [memory]; exact c.view,pc,status,pc,by rw [e.stack];exact stack,live.trans c.live,
    v.trans c.vector,th.trans c.thread,fp.trans c.fpsr,regs,MemoryFrame.perm f⟩

end Quic.OnStreamWrite.ARM64
