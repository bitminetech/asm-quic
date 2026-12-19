import Proofs.QuicFrameStreamARM64Active

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 4, [(.write, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩]

theorem beginFields (e : Loaded load a) (k : Unpacked a s) (p10 : At a s 40) :
    ∃ t, Runs a (beginLog (buffers a)) s t ∧
      Reading a [BitVec.ofNat 64 a.input.q.conn] 8 a.input.q.first t ∧ At a t 56 := by
  have c := k.base
  have cell := e.geometry.args_fit 0 (by decide) (by decide)
  let dest := (buffers a).args os.profile + BitVec.ofNat 64 0
  let val := BitVec.ofNat 64 a.input.q.conn
  have pos : frameBase (buffers a) + 64 = dest := by
    unfold dest
    rw [args_eq]
    exact (BitVec.add_zero _).symm
  let u11 := opf90023e8 s
  have r10 := site10 e p10 (aligned_sp e c.sp) (by rw [c.sp,pos]; exact c.frame.write e _ _ (.inr (.inr cell.write)))
  have whereAt : s.sp + 64 = dest := by rw [c.sp,pos]
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u11) (v := dest) (w := val)
    (.inr cell.write) (by rw [← whereAt]; unfold val; rw [← k.conn]; rfl)
  have p11 : At a u11 44 := by
    refine ⟨?_,c.live,frame⟩
    change s.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have view : View a.b (bytes u11.mem) (original a) := by
    rw [mem]
    exact c.view.stack e.geometry cell.read _
  have words : Records os.profile a.b (bytes u11.mem) [val] := by
    rw [mem]
    exact (Records.empty _ _ _).push e.geometry _ (by decide) rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes u11.mem) := by
    rw [mem]
    exact spill_keep e c.spill (d := 0) (by decide) _
  let u12 := opaa1403e0 u11
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op910123e2 u12
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := opd280010a u13
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,p13.live,p13.frame⟩
    change u13.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have rest := r11.append (r12.append (r13))
  have run := r10.append rest
  refine ⟨u14,?_,⟨⟨⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,words,
    k.state,k.packet,k.output,k.kind,k.stop,k.packet,?_,rfl⟩,k.first⟩,p14⟩
  · simpa only [beginLog,observe,c.sp,List.nil_append,List.cons_append] using run
  · change s.sp + 72 = _
    rw [c.sp,args_eq,BitVec.add_assoc]
    rfl

end Quic.FrameStream.ARM64
