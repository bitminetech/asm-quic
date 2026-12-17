import Proofs.QuicStreamNewARM64Alloc

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def startLog (p : Buffers) :=
  pushLog p ++ (connectLog p ++ (tableLog p ++ (strideLog p ++ allocLog p)))

theorem enter (e : Loaded load a) :
    ∃ t, Runs a (startLog (buffers a)) a.initial t ∧ AllocCall a t := by
  obtain ⟨u,save,init⟩ := push_all e
  obtain ⟨v,prep,ctl,pc,req⟩ := connect e init
  obtain ⟨w,table,ctl',pc',req',base,a0,a1,x⟩ :=
    read_table e ctl pc req
  obtain ⟨y,write,ready,req'',base',a0',a1'⟩ :=
    stage_stride e ctl' pc' x req' base a0 a1
  obtain ⟨t,call,h⟩ := call_alloc e ready req'' base' a0' a1'
  exact ⟨t,save.append (prep.append (table.append (write.append call))),h⟩

theorem input_address (a : Invocation os) :
    inputCell (buffers a) = inCell os.profile (buffers a) := by cases os <;> rfl

theorem output_address (a : Invocation os) :
    outputCell (buffers a) = outCell os.profile (buffers a) := by cases os <;> rfl

theorem AllocCall.key_eq (e : Loaded load a) (k : AllocCall a s) :
    Quic.AllocSlot.ARM64.key a.calls.alloc.actualEntry s =
      key os.profile (buffers a) a.input.layout (selected a.input.layout (original a)) := by
  have stride : readLE (bytes s.mem) (inCell os.profile (buffers a)).toNat 8 = 352 := by
    rw [← input_address]
    have small : readLE (bytes s.mem) (inputCell (buffers a)).toNat 8 < 2^64 :=
      Quic.StreamDropRx.readLE_bound _ _ _
    have same := congrArg BitVec.toNat k.stride
    simp only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at same
    exact same
  have room := Resources.room (p := buffers a) a.input
  have hdr : Quic.StreamFree.Header a.input.layout.base (original a) :=
    (show Input a.input.layout (buffers a).extent (original a) (request a) a.input.members from a.input.input).header
  have key := k.view.allocKey e.geometry room hdr stride
  change Quic.AllocSlot.Registered.publicKey a.calls.alloc.actualEntry
    (reg s 0) (reg s 1) (reg s 2) (reg s 3) s.sp (reg s 30) (bytes s.mem) = _
  rw [k.a0,k.a1,k.a2,k.a3,k.link,k.sp,input_address,output_address]
  exact key

theorem alloc_stack (e : Loaded load a) :
    ((buffers a).stackBase os.profile).toNat % 16 = 0 := by
  have h : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  have lo := e.geometry.stackNonWrapping
  rw [e.geometry.baseNat]
  rw [(sizes os (buffers a)).stack] at lo ⊢
  omega

end Quic.StreamNew.ARM64
