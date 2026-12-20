import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86GateRun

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
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

theorem gatePermissions (e : Loaded l a) (z : GateImage a ring) :
    GatePermissions os.profile a.b ring (gateGrant a) := by
  refine ⟨?_,?_,?_⟩
  · intro k mem v live
    exact (z.fetch k mem v live).1
  · intro v live
    exact (e.readable v live).1
  · intro v live
    exact (e.writable v (.inr (.inr (.inr (.inr live))))).1

theorem gateBound (e : Loaded l a) (z : GateImage a ring) :
    GateLoad l ring a.b := e.caller ▸ z.binding

theorem gatePosition (e : Loaded l a) (z : GateImage a ring) :
    ring.actualEntry = a.b.child .admission - 0x5dc0 ∧
    ring.actualCall = a.b.child .admission + 33 ∧
    GateIsolation os.profile a.b ring (gateBase os.profile a.b + 48) := by
  have bind := gateBound e z
  have pos := bind.position e.incoming.1 e.located e.link
  refine ⟨?_,pos.2.trans (by cases os <;> rfl),
    e.geometry.isolate bind.code pos.2 (d := 48) (by decide) (by decide)⟩
  rw [ring.entryIdentity,bind.target,pos.1,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    BitVec.add_comm ring.slide,← BitVec.add_assoc]
  cases os <;> rfl

theorem gateStackBase (h : LiveGate a s ctx) :
    MayElicit.X86Frame.link s = gateBase os.profile a.b := by
  change s.regs.rsp-64 = _
  rw [h.sp]; rfl

theorem gateSlot (h : LiveGate a s ctx) :
    MayElicit.X86Frame.slot s = gateBase os.profile a.b + 48 := by
  rw [← gateStackBase h]
  unfold MayElicit.X86Frame.slot MayElicit.X86Frame.frame MayElicit.X86Frame.link
  bv_omega

theorem gateCanonical (e : Loaded l a) (z : GateImage a ring) :
    canonical (a.b.child .admission) = true ∧ canonical ring.actualEntry = true ∧
    canonical (a.b.child .admission + 38) = true := by
  have g := e.geometry
  have first : (gateRegion os.profile a.b ring .gate).Contains (a.b.child .admission) := by
    change (Region.mk _ (MayElicit.Resources.size os.profile .gate)).Contains _
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by dsimp only; cases os <;> decide)⟩
  have second : (gateRegion os.profile a.b ring .ring).Contains ring.actualEntry := by
    change (Region.mk _ (MayElicit.Resources.size os.profile .ring)).Contains _
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by dsimp only; cases os <;> decide)⟩
  have third : (gateRegion os.profile a.b ring .gate).Contains (a.b.child .admission+38) :=
    offset_in (g.gateValid z.binding.code .gate) (a := a.b.child .admission) (d := 38)
      (w := 162) (by cases os <;> exact includes (Nat.le_refl _)) (by decide)
  exact ⟨(z.fetch .gate (by simp) _ first).2,(z.fetch .ring (by simp) _ second).2,
    (z.fetch .gate (by simp) _ third).2⟩

end Quic.StreamOut.X86_64
