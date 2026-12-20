import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86GatePermissions

namespace Quic.StreamOut.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

theorem readyGate (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s ctx)
    (o : Quic.RingFree.X86_64.OS) (load : Load o.profile)
    (target : load.actualEntry = ring.actualEntry) (site : load.actualCall = ring.actualCall) :
    MayElicit.X86Frame.ExecutionEntry o load (a.b.child .admission) (gateGrants a) s := by
  have g := e.geometry
  have al : (gateBase os.profile a.b).toNat % 16 = os.profile.stack := by
    have finish := g.gateEnd
    have := g.fp_aligned
    have val : os.profile.stack = 8 := by cases os <;> rfl
    rw [val] at finish ⊢
    omega
  have code := z.code s.mem h.frame.outside
  obtain ⟨dest,branch,iso⟩ := gatePosition e z
  obtain ⟨_,ringOk,contOk⟩ := gateCanonical e z
  have base := gateStackBase h
  have slot := gateSlot h
  have gateSize : MayElicit.Resources.size os.profile .gate = 162 := by cases os <;> rfl
  have ringSize : MayElicit.Resources.size os.profile .ring = Quic.RingFree.X86_64.byteImage.length :=
    by cases os <;> rfl
  have next : nextLength os.profile = 9 := by cases os <;> rfl
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have gate := iso.frameGate
  rw [gateSize] at gate
  have ret : s.regs.rsp = gateBase os.profile a.b + 64 := by
    rw [h.sp,gateBase]; bv_omega
  have inputs : MayElicit.X86Frame.inputs s =
      dataWords os.profile a.b ++ [s.regs.rsp] := by
    rw [MayElicit.X86Frame.inputs,h.arg0,h.arg1,h.arg2,h.arg3]
    rfl
  have prefixEntry : MayElicit.X86Frame.Entry (a.b.child .admission) s := by
    refine ⟨h.pc,h.live,code.image,?_,dest ▸ ringOk⟩
    change Apart (MayElicit.X86Frame.link s) 64 _ _
    rw [base]
    exact fun i j hi hj => gate i j hi (Nat.lt_of_lt_of_le hj (by decide))
  have stk : inside (a.b.scratch os.profile) (gateBase os.profile a.b) 64 := g.lowRange
  have extent : (Region.mk (gateBase os.profile a.b) 72).Valid := by
    have h := subvalid g.stack g.gateStack
    rw [st] at h
    exact h
  refine ⟨prefixEntry,target.trans dest,site.trans branch,?_,code.middle,code.exitImage,h.direction,
    ?_,contOk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [target]; exact code.ringImage
  · rw [h.returning]
    exact (e.executable _ (g.site (d := callOffset (gateCall ctx.c) + 5) (by rw [size os];cases ctx.c <;> decide))).2
  · rw [h.arg0]; exact iso.connAligned
  · rw [slot]; exact iso.slotAligned
  · rw [base]; exact al.trans st
  · rw [h.arg0]; exact iso.connExtent
  · rw [slot]; exact iso.slotExtent
  · rw [base]; exact subvalid iso.stack (includes (by decide : 8 ≤ 64))
  · rw [target,← ringSize]; exact iso.ringExtent
  · rw [site,← next]; exact iso.callExtent
  · rw [site,slot,← next]; exact iso.slotCall
  · rw [h.arg0]
    exact fun i hi => (e.readable _ (.inl (offset_in g.state g.connRange
      (Nat.lt_of_lt_of_le hi (by decide))))).1
  · rw [base]
    exact fun i hi => (e.readable _ (.inr (.inr (.inr
      (submem (Geometry.scratchStack _ _) (offset_in g.scratch stk hi)))))).1
  · rw [base]
    exact fun i hi => (e.writable _ (.inr (.inr (.inr (.inr (offset_in g.scratch stk hi)))))).1
  · rw [target,← ringSize]
    exact fun i hi => (z.fetch .ring (by simp) _ (offset_in (g.gateValid z.binding.code .ring)
      (a := ring.actualEntry) (includes (Nat.le_refl _)) hi)).1
  · rw [← gateSize]
    exact fun i hi => (z.fetch .gate (by simp) _ (offset_in (g.gateValid z.binding.code .gate)
      (a := a.b.child .admission) (includes (Nat.le_refl _)) hi)).1
  · rw [slot,h.arg0]; exact iso.slotConn.flip
  · rw [base,target,← ringSize]; exact iso.frameRing
  · rw [base]; exact gate
  · rw [inputs,base]
    intro v mem
    rcases List.mem_append.mp mem with hit|last
    · exact (g.dataAccess z.binding.code hit).2.1
    · obtain rfl := List.mem_singleton.mp last
      rw [ret]
      intro i j hi hj eq
      rw [BitVec.add_assoc,show (64 : Address) = BitVec.ofNat 64 64 from rfl,← BitVec.ofNat_add] at eq
      have lo : (gateBase os.profile a.b + BitVec.ofNat 64 i).toNat =
          (gateBase os.profile a.b).toNat + i :=
        offset_nat extent (d := i) (w := 1) (by change i+1 ≤ 72;omega) (by decide)
      have high : (gateBase os.profile a.b + BitVec.ofNat 64 (64+j)).toNat =
          (gateBase os.profile a.b).toNat + (64+j) :=
        offset_nat extent (d := 64+j) (w := 1) (by change 64+j+1 ≤ 72;omega) (by decide)
      rw [eq,high] at lo
      omega
  · rw [h.arg4,← gateSize]; exact iso.outGate
  · rw [h.arg4,ret]
    intro i j hi hj eq
    rw [BitVec.add_assoc,show (64 : Address) = BitVec.ofNat 64 64 from rfl,← BitVec.ofNat_add] at eq
    exact iso.outStack i (64+j) hi (by rw [st];omega) eq

end Quic.StreamOut.X86_64
