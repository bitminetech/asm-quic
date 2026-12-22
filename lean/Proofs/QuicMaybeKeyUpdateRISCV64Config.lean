import Proofs.QuicMaybeKeyUpdateRISCV64Guard

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

open Quic.HeapFree.RISCV64 (Condition)

def configLog (base st : Address) (g : Gate) : List Event :=
  [getWord base st 60 200,quiet base 64] ++
    if g.configured = 0 then [quiet base 68,quiet base 72] else []

theorem configStep (e : Entry p base s perm) (r : Ready p base s t) (pos : At p base s t 60) :
    ∃ u, Path base t (configLog base (statePtr s) (control p s)) u ∧ Ready p base s u ∧
      At p base s u 76 ∧ HasWord u 6 (threshold (control p s).configured) := by
  have h : mappedBytes (view p t) (statePtr s+200) 8 = (control p s).configured := by
    rw [wordRead]
    change _ = Quic.CrxTouches.Registered.read64 (view p s).byteAt (statePtr s+200)
    apply Quic.InstallKeys.wordSame
    exact fun _ hj => r.outside e _ ((Quic.DeriveKeys.slice (i:=200) (k:=8) e.layout.state
      (by decide) (by decide) (Nat.le_refl _)).away hj)
  have al : (statePtr s+200).toNat % 8 = 0 := by
    have loc : (statePtr s+200).toNat = (statePtr s).toNat+200 :=
      Quic.DeriveKeys.pos e.layout.state.bound (i:=200) (by decide)
    have := e.layout.stateAlign
    omega
  obtain ⟨pre,b1⟩ := pos.load8 e r.state (.inr (valid _ (by decide))) 6 (valid _ (by decide)) 200
    site60 (d:=statePtr s+200) rfl (.inr ⟨rfl,.inr rfl⟩) al
  rw [h] at pre b1
  have event : observe (offset base 60) 60 t = getWord base (statePtr s) 60 200 := by
    rw [← reg25 r.state];rfl
  rw [event] at pre
  have r1 := r.setReg (by decide) (by decide) (by decide) b1
  have val := written b1 (by decide)
  obtain ⟨mid,b2⟩ := b1.branch e val (.inr (valid _ (by decide))) (zero _) (.inl rfl) .ne 12 site64
    (dest:=76) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  unfold threshold configLog
  by_cases z : (control p s).configured = 0
  · have no : ¬Condition.ne.holds (control p s).configured 0 = true := by simp [Condition.holds,z]
    simp only [if_neg no] at mid b2
    rw [if_pos z,if_pos z]
    have r2 := r1.skip b2
    obtain ⟨upper,b3⟩ := b2.upper e
    have r3 := r2.setReg (by decide) (by decide) (by decide) b3
    obtain ⟨lower,b4⟩ := b3.addi e (written b3 (by decide)) (.inr (valid _ (by decide))) 6
      (valid _ (by decide)) 576 site72
    exact ⟨_,pre.trans (mid.trans (upper.trans lower)),r3.setReg (by decide) (by decide) (by decide) b4,
      b4,written b4 (by decide)⟩
  · have yes : Condition.ne.holds (control p s).configured 0 = true := decide_eq_true z
    simp only [if_pos yes] at mid b2
    rw [if_neg z,if_neg z,List.append_nil]
    exact ⟨_,pre.trans mid,r1.jump b2,b2,val.jump⟩

end Quic.MaybeKeyUpdate.RISCV64
