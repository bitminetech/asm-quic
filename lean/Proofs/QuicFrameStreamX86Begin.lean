import Proofs.QuicFrameStreamX86Active

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 34, 5, [(.write, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 39, 3, []⟩,
   ⟨p.entry + 42, 5, []⟩,
   ⟨p.entry + 47, 6, []⟩]

theorem beginFields (e : Loaded load a) (k : Unpacked a s) (p12 : At a s 34) :
    ∃ t, Runs a (beginLog (buffers a)) s t ∧
      Reading a [BitVec.ofNat 64 a.input.q.conn] 8 a.input.q.first t ∧ At a t 53 := by
  have c := k.base
  have cell := e.geometry.args_fit 0 (by decide) (by decide)
  let dest := (buffers a).args os.profile + BitVec.ofNat 64 0
  let val := BitVec.ofNat 64 a.input.q.conn
  have pos : frameBase (buffers a) + 32 = dest := by
    unfold dest
    rw [args_eq]
    exact (BitVec.add_zero _).symm
  let u13 := op4889442420 s
  have r12 := site12 e p12
  have whereAt : s.regs.rsp + 32 = dest := by rw [c.sp,pos]
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u13) (v := dest) (w := val)
    (.inr cell.write) (by rw [← whereAt]; unfold val; rw [← k.conn]; rfl)
  have p13 : At a u13 39 := by
    refine ⟨?_,c.live,frame⟩
    change s.rip + 5 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have view : View a.b (bytes u13.mem) (original a) := by
    rw [mem]
    exact c.view.stack e.geometry cell.read _
  have words : Records os.profile a.b (bytes u13.mem) [val] := by
    rw [mem]
    exact (Records.empty _ _ _).push e.geometry _ (by decide) rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes u13.mem) := by
    rw [mem]
    exact spill_keep e c.spill (d := 0) (by decide) _
  let u14 := op4889ef u13
  have r13 := site13 e p13
  have p14 : At a u14 42 := by
    refine ⟨?_,p13.live,p13.frame⟩
    change u13.rip + 3 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := op488d542428 u14
  have r14 := site14 e p14
  have p15 : At a u15 47 := by
    refine ⟨?_,p14.live,p14.frame⟩
    change u14.rip + 5 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := op41bb08000000 u15
  have r15 := site15 e p15
  have p16 : At a u16 53 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change u15.rip + 6 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have rest := r13.append (r14.append (r15))
  have run := r12.append rest
  refine ⟨u16,?_,⟨⟨⟨frame,view,spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,words,
    k.state,k.packet,k.output,k.kind,k.stop,k.packet,?_,rfl⟩,k.first⟩,p16⟩
  · simpa [beginLog,observe,c.sp,Ea.addr,Ea.offset,Regs.get,Size.bytes,p12.pc,p13.pc,p14.pc,p15.pc] using run
  · change s.regs.rsp + 40 = _
    rw [c.sp,args_eq,BitVec.add_assoc]
    rfl

end Quic.FrameStream.X86_64
