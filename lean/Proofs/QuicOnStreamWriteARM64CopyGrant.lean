import Proofs.QuicOnStreamWriteARM64EnterCopy

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.Copy.Registered (EntryGeometry)
open Quic.StreamFree.Registered (subinside)

def payload (a : Invocation os) := a.b.copyBuffers os.profile a.x

theorem copy_geometry (e : Loaded load a) (room : Space a.x) (more : 0 < a.x.count) :
    EntryGeometry os.profile (payload a) :=
  (e.geometry.copyGrant e.input room more).geometry

theorem copy_ret (e : Loaded load a) : (payload a).returnPC = continuation a.calls.copy :=
  (return_sites e.link e.located e.incoming.1).2.2.2 a.x

theorem copy_sp (a : Invocation os) :
    (payload a).stack = frameBase a.b := by
  change a.b.childSP os.profile = _
  rw [Buffers.childSP,frame_eq a.b os]
  cases os <;> change a.b.fp _ - 0 = _ <;> bv_omega


theorem copy_slice {r : Region} {v : Address} {count i n : Nat} (valid : (Region.mk v count).Valid)
    (span : inside r v count) (fit : i+n ≤ count) (nonzero : n ≠ 0) :
    inside r (Quic.Copy.address v i) n :=
  subinside span (inside_offset valid fit (Nat.pos_of_ne_zero nonzero))

theorem copy_entry (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) :
    Quic.Copy.ARM64.Loaded (copyOS os) (copyLoad os a.calls.copy) s ∧
      Quic.Copy.ARM64.key (os := copyOS os) (copyLoad os a.calls.copy) s = payload a := by
  have grant := e.geometry.copyGrant e.input room more
  have src : Quic.Copy.ARM64.getSrc s = (payload a).src := k.source
  have dst : Quic.Copy.ARM64.getDst s = (payload a).dst := k.destination
  have arg : Quic.Copy.ARM64.getCount s = a.b.request os.profile := k.size
  have cell := request_cell e
  have count : (s.mem.read64 (Quic.Copy.ARM64.getCount s)).toNat = a.x.count := by
    rw [arg,read_word _ _ cell.fit,k.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.input.smallCount]
  have sp := k.held.sp.trans (copy_sp a).symm
  have entry : (copyLoad os a.calls.copy).actualEntry = a.b.copy := by
    cases os <;> exact e.located.copy.symm
  have ret : Copy.Registered.continuation (copyLoad os a.calls.copy) = (payload a).returnPC := by
    cases os <;> exact (copy_ret e).symm
  have key : Quic.Copy.ARM64.key (os := copyOS os) (copyLoad os a.calls.copy) s = payload a := by
    rw [Quic.Copy.ARM64.key,count,src,dst,arg,sp,entry,ret]; rfl
  refine ⟨⟨?_,k.pc.trans entry.symm,k.held.live,?_,?_,?_,?_,?_⟩,key⟩
  · rw [key]; cases os <;> exact copy_geometry e room more
  · rw [entry]; exact (k.held.frame.text e).copy
  · rw [arg]; exact k.held.frame.read e _ _ (.inr (.inr cell.read))
  · rw [count,src,dst]
    intro i n fit
    by_cases empty : n = 0
    · subst n; exact ⟨rfl,rfl⟩
    have g := copy_geometry e room more
    have len : (payload a).count = a.x.count := by simp only [payload,Buffers.copyBuffers]
    rw [← len] at fit
    have source : inside a.b.input (payload a).src (payload a).count := by simp only [payload,Buffers.copyBuffers];exact grant.source
    have target : inside a.b.arena (payload a).dst (payload a).count := by simp only [payload,Buffers.copyBuffers];exact grant.target
    exact ⟨k.held.frame.read e _ _ (.inl (copy_slice g.srcValid source fit empty)),
      k.held.frame.write e _ _ (.inl (copy_slice g.dstValid target fit empty))⟩
  · rw [k.held.sp,frame_eq _ os]; exact e.geometry.fp_aligned
  · rw [ret]; cases os <;> exact k.link

end Quic.OnStreamWrite.ARM64
