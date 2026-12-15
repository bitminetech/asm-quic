import Proofs.QuicV2ARM64Copied

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t u : State} {v : Nat}

structure Ready (a : Call os) (v : Nat) (s : State) : Prop where
  more : a.key.first < a.key.extent.toNat
  first : Quic.Vget.reference a.bytes = .ok (a.key.first,v,a.bytes.drop a.key.first)
  pc : s.pc = a.l.actualEntry + 76
  running : s.status = .Running
  stack : s.sp = frameBase a.s
  stable : platform s = platform a.s
  work : Work a.s s.mem
  src : copySource s = cursor a.key
  last : s.readReg64 (.gpr 1) = a.key.wire + a.key.extent
  r19 : s.readReg64 (.gpr 19) = entryWire a.s
  r21 : s.readReg64 (.gpr 21) = entryOut a.s
  r22 : s.readReg64 (.gpr 22) = BitVec.ofNat 64 v

theorem Ready.before (e : Ready a v s) :
    (s.readReg64 (.gpr 0)).toNat < (s.readReg64 (.gpr 1)).toNat := by
  change (copySource s).toNat < _
  rw [e.src,e.last,a.endNat,a.cursorNat (Nat.le_of_lt e.more)]
  exact Nat.add_lt_add_left e.more _

theorem Ready.size (e : Ready a v s) : (boundedCount s).toNat = clipped a.key := by
  have rem : (secondRemaining s).toNat = a.key.extent.toNat - a.key.first := by
    change ((s.readReg64 (.gpr 1)) - copySource s).toNat = _
    rw [BitVec.toNat_sub,e.last,e.src,a.endNat,a.cursorNat (Nat.le_of_lt e.more)]
    have h := e.more
    have bound : a.key.wire.toNat + a.key.extent.toNat < 2^64 := a.owned.extent
    omega
  unfold boundedCount clipped
  rw [rem]
  split
  · rw [rem];omega
  · change 8 = _;omega

def prep (k : Public) :=
  spillsTrace k.base (sp k) ++ copyEvents k.base (cursor k) (sp k + 96) 0 (clipped k)

structure Prepared (a : Call os) (s t : State) : Prop where
  route : Route a.l.actualEntry s (prep a.key) [] t
  stable : platform t = platform s
  pc : t.pc = a.l.actualEntry + 128
  run : t.status = .Running
  stack : t.sp = frameBase a.s
  work : Work a.s t.mem
  addr : stagedPointer t = frameBase a.s + 96
  saved : t.mem.read64 (frameBase a.s + 128) = cursor a.key
  size : (stagedCount t).toNat = clipped a.key
  copy : ∀ j < clipped a.key,
    t.mem.read8 (relativeAddress (stagedPointer t) j) = a.s.mem.read8 (relativeAddress (cursor a.key) j)
  r19 : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  r21 : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  r22 : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)

theorem offset96 (fp : Word) : fp+96+8 = fp+104 ∧ fp+96+16 = fp+112 := by
  simp [BitVec.add_assoc]

theorem prepare (e : Ready a v s) : ∃ t, Prepared a s t := by
  have setup : StageEntry a.l.actualEntry s := by
    refine ⟨e.pc,e.running,(e.work.reject e.stack e.running).stackAligned,e.before,e.work.body,?_,?_,?_,?_⟩
    · rw [e.stack];exact e.work.write (a.write 128 (by decide))
    · rw [e.stack];exact e.work.write (a.write 104 (by decide))
    · rw [e.stack];exact subApart (off := 128) a.frameBody (by decide)
    · rw [e.stack];exact subApart (off := 104) a.frameBody (by decide)
  obtain ⟨q,kept,path,pc,run,stack,mem,src,dst,cnt,ix,pos,bound,regs⟩ := stage_fetched _ _ setup
  have work : Work a.s q.mem := by
    rw [mem,stageMemory,e.stack]
    exact (e.work.put 128 (by decide) (by decide) _).put 104 (by decide) (by decide) _
  have size : (copyCount q).toNat = clipped a.key := by rw [cnt,e.size]
  rw [e.src] at src
  rw [e.stack] at dst
  have loop : CopyLoopEntry a.l.actualEntry q := by
    refine ⟨pc,run,⟨by rw [ix];exact pos,bound⟩,work.body,?_,?_,?_,?_⟩
    · rw [size,src];exact a.cursorRead work
    · rw [dst]
      intro i hi
      exact work.write (a.copyWrite i (by omega))
    · rw [src,dst,size]
      exact subApart (off := 96) a.cursorApart (by have := a.clipBound; omega)
    · rw [dst]
      exact subApart (off := 96) a.frameBody (by omega)
  obtain ⟨t,same,walk,atCall,live,spEq,_,toDst,_,_,r19,r21,r22,bytes⟩ := copy_loop_fetched _ _ loop
  simp only [ix,show (0 : Word).toNat = 0 by rfl,BitVec.toNat_zero,Nat.sub_zero,src,dst,size] at walk bytes
  have addr : stagedPointer t = frameBase a.s + 96 := toDst.trans dst
  refine ⟨t,?_,same.trans kept,atCall,live,spEq.trans (stack.trans e.stack),?_,addr,?_,?_,?_,
    r19.trans (regs 19 (by decide)),r21.trans (regs 21 (by decide)),r22.trans (regs 22 (by decide))⟩
  · have eq : stageTrace a.l.actualEntry s = spillsTrace a.key.base (sp a.key) := by
      simp only [stageTrace,spillsTrace,e.stack];rfl
    rw [eq] at path
    exact (Route.body path).append (.scalar walk)
  · rw [bytes]
    exact copyWork _ _ _ _ _ (by simpa using a.clipBound) work
  · rw [bytes]
    refine (copyWord _ _ _ _ _ 128 a.clipBound (by decide) (by decide)).trans ?_
    rw [mem,stageMemory,e.stack,e.src]
    exact (readOther _ _ _ 128 104 (by decide) (by decide) (by decide)).trans (read64_write64 ..)
  · have value : stagedCount t = boundedCount s := by
      rw [stagedCount,addr,(offset96 _).1,bytes]
      refine (copyWord _ _ _ _ _ 104 a.clipBound (by decide) (by decide)).trans ?_
      rw [mem,stageMemory,e.stack]
      exact read64_write64 ..
    rw [value,e.size]
  · intro j hj
    rw [addr,bytes,copied q.mem q.mem (cursor a.key) (frameBase a.s + 96) 0 (clipped a.key) j (by simpa using a.clipBound) (by omega) (by omega)]
    simp only [Memory.read8,work.span a.cursorApart j hj]

end Quic.V2.ARM64
