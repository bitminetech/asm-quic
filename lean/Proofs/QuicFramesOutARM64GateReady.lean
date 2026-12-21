import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutARM64GateImage
import Proofs.QuicFramesOutARM64GatePermissions

namespace Quic.FramesOut.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

theorem readyGate (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s ctx)
    (o : Quic.RingFree.ARM64.OS) (load : Load o.profile)
    (target : load.actualEntry = ring.actualEntry) (site : load.actualCall = ring.actualCall) :
    MayElicit.ARM64Frame.ExecutionEntry o load (a.b.child .admission) s := by
  have g := e.geometry
  have al : (gateBase os.profile a.b).toNat % 16 = os.profile.stack := by
    have finish := g.gateEnd
    have := g.fp_aligned
    have val : os.profile.stack = 0 := by cases os <;> rfl
    rw [val] at finish ⊢
    omega
  have code := z.code s.mem h.frame.outside (Quic.StreamAdvance.ARM64.MemoryFrame.perm h.frame)
  obtain ⟨dest,branch,iso⟩ := gatePosition e z
  have base := gateStackBase h
  have conn : MayElicit.ARM64Frame.reg s 0 = a.b.connection := h.arg0
  have out : MayElicit.ARM64Frame.reg s 4 = localPtr os.profile a.b 56 := h.arg4
  have align : (gateBase os.profile a.b).toNat % 16 = 0 :=
    al.trans (by cases os <;> rfl)
  have inputs : MayElicit.ARM64Frame.inputs s = dataWords os.profile a.b := by
    have p : MayElicit.ARM64Frame.reg s 1 = a.b.packet + 40 := h.arg1
    have q : MayElicit.ARM64Frame.reg s 2 = gateSpace os.profile a.b := h.arg2
    have w : MayElicit.ARM64Frame.reg s 3 = localPtr os.profile a.b 48 := h.arg3
    rw [MayElicit.ARM64Frame.inputs,conn,p,q,w]
    rfl
  have gateSize : MayElicit.Resources.size os.profile .gate = 152 := by cases os <;> rfl
  have ringSize : MayElicit.Resources.size os.profile .ring = 28 := by cases os <;> rfl
  have next : nextLength os.profile = 8 := by cases os <;> rfl
  have st : os.profile.stack = 0 := by cases os <;> rfl
  have gate := iso.frameGate
  rw [gateSize] at gate
  have prefixEntry : MayElicit.ARM64Frame.Entry (a.b.child .admission) s := by
    refine ⟨h.pc,h.live,?_,?_,fun i => code.image i.val (by omega),?_⟩
    · apply Quic.StreamAdvance.ARM64.spAligned_of_mod
      rw [h.sp]
      exact g.nested_aligned.trans st
    · intro i
      rw [base]
      exact h.frame.write e _ _ (g.lowWrite (d := 8*i.val) (by omega))
    · rw [base]
      exact fun i j hi hj => gate i j (by omega) (by omega)
  refine ⟨prefixEntry,target.trans dest,site.trans branch,?_,fun i _ hi => code.image i hi,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [target]; exact code.ringImage
  · rw [base]; exact align
  · rw [conn]; exact iso.connAligned
  · rw [base]; exact iso.slotAligned
  · rw [conn]; exact subvalid g.state g.gateConnection
  · rw [base]; exact iso.slotExtent
  · rw [target,← ringSize]; exact iso.ringExtent
  · rw [site,← next]; exact iso.callExtent
  · rw [site,base]; simpa only [next] using iso.slotCall
  · rw [base,conn]; exact iso.slotConn
  · rw [target,base,← ringSize]; exact iso.frameRing
  · rw [base]; exact gate
  · rw [inputs,base]
    exact fun _ hit => (g.dataAccess z.binding.code hit).2.1
  · rw [inputs]
    exact fun _ hit => h.frame.read e _ _ (g.dataAccess z.binding.code hit).1
  · rw [base]
    intro k mem
    simp only [MayElicit.ARM64Frame.frameSlots,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.frame.read e _ _ (g.lowRead (d := 0) (by decide))
    · exact h.frame.read e _ _ (g.lowRead (d := 8) (by decide))
    · exact h.frame.read e _ _ (g.lowRead (d := 16) (by decide))
    · exact h.frame.read e _ _ (g.lowRead (d := 24) (by decide))
    · exact h.frame.read e _ _ (g.lowRead (d := 32) (by decide))
    · exact h.frame.read e _ _ (g.lowRead (d := 40) (by decide))
    · exact h.frame.read e _ _ (g.lowRead (d := 48) (by decide))
    · exact h.frame.read e _ _ (g.lowRead (d := 56) (by decide))
  · rw [base]; exact h.frame.write e _ _ (g.lowWrite (d := 56) (by decide))
  · rw [out]; exact h.frame.write e _ _ g.outWrite
  · rw [out,base]
    have t := iso.outStack
    rw [st,Nat.add_zero] at t
    exact t
  · rw [out,← gateSize]; exact iso.outGate

end Quic.FramesOut.ARM64
