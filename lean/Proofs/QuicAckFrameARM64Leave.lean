import Proofs.QuicAckFrameARM64Answer

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

theorem leave (e : Loaded l a) (p160 : At a s 640) (c : Core a s)
    (w : Address) (v : reg s 0 = w) :
    ∃ t, Runs a (answerLog a.b ++ exitLog a.b) s t ∧
      Done 0 a (written (bytes s.mem) a.b.answer w) t := by
  have out : inside a.b.output a.b.answer 8 := by simp [inside,Buffers.output]
  have fit : a.b.answer.toNat + 8 ≤ 2^64 := e.geometry.output
  let u161 := opf90002c0 s
  have store : u161.mem = s.mem.write64 a.b.answer w := by
    simp only [u161,opf90002c0,c.answer,v]
  have f : Framed a u161 := by
    apply p160.frame.extend
    rw [store]
    exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inl out) hi)
  have r160 := site160 e p160 (by rw [c.answer];exact Framed.write e p160.frame _ _ (.inl out))
  have p161 : At a u161 644 := by
    refine ⟨?_,p160.live,f⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p160.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u162 := opd2800000 u161
  have r161 := site161 e p161
  have p162 : At a u162 648 := by
    refine ⟨?_,p161.live,p161.frame⟩
    change u161.pc + BitVec.ofNat 64 4 = _
    rw [p161.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u163 := op9100c3ff u162
  have r162 := site162 e p162
  have p163 : At a u163 652 := by
    refine ⟨?_,p162.live,p162.frame⟩
    change u162.pc + BitVec.ofNat 64 4 = _
    rw [p162.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have view : bytes u163.mem = written (bytes s.mem) a.b.answer w := by
    change bytes u161.mem = _
    rw [store,store8_bytes _ _ _ fit]
  have ep : Epilogue a (written (bytes s.mem) a.b.answer w) u163 := by
    refine ⟨p163.frame,view,by rw [view];exact Saved.answer e c.saved w,p163.live,c.vector,
      ⟨c.fixed 18 (by decide),rfl⟩,c.fixed 25 (by decide),c.fixed 26 (by decide),
      c.fixed 27 (by decide),c.fixed 28 (by decide),?_⟩
    change s.sp + 48 = _
    rw [c.sp,← frame_eq _ os,frameBase,saveBase,buffers]
    bv_omega
  obtain ⟨t,r,h,_⟩ := restore_exit (code := 0) e ep p163.pc rfl
  refine ⟨t,Path.append ?_ r,h⟩
  have run := r160.append (r161.append (r162))
  simp only [observe,c.answer] at run
  exact run

end Quic.AckFrame.ARM64
