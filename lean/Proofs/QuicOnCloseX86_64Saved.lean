import Proofs.QuicOnCloseX86_64Deliver
import Expected.QuicOnCloseX86_64World

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)

theorem savedAfter (h : Back c t es) (yes : c.d.active) (f : Closed c (launchClose c t) u)
    {i : Nat} (pos : i = 16 ∨ i = 24) :
    u.mem.readSize .q (atByte c.d.base i) = t.mem.readSize .q (atByte c.d.base i) := by
  have mem : (written c t).mem = changed c t := by
    rw [changed,if_neg yes.1];exact (writeRun c h yes.1 yes.2).2.1
  have size : ownSize os.profile = 32 := by cases os <;> rfl
  have push : MemoryFrame (c.d.d.b.stack os.profile).Contains (reasoned c (written c t)).mem
      (launchClose c t).mem := by
    refine MemoryFrame.word _ (c.d.d.b.low+16) (c.d.entry+88) ?_
    intro j hj
    have top := c.loans.stack
    have size : (c.d.d.b.stack os.profile).size = 24 := by cases os <;> rfl
    simp only [Data.stack,size] at top
    unfold Region.Contains
    rw [size]
    change c.d.d.b.low.toNat ≤ (atByte (atByte c.d.d.b.low 16) j).toNat ∧
      (atByte (atByte c.d.d.b.low 16) j).toNat < c.d.d.b.low.toNat+24
    rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
    omega
  let mask := fun x => ∃ j : Nat, j < 8 ∧ x = atByte c.d.base j
  have write : MemoryFrame mask (written c t).mem (reasoned c (written c t)).mem :=
    MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  refine (f.read64 _ (c.loans.savedLocal yes (by omega))).trans
    ((push.read64 _ ?_).trans ((write.read64 _ ?_).trans (savedAgain c mem (by omega))))
  · intro j hj
    have hb := c.loans.baseNat
    have ht := c.loans.stack
    simp only [Data.stack,size] at ht
    change ¬ (c.d.d.b.stack os.profile).Contains (atByte (atByte c.d.base i) j)
    unfold Region.Contains
    rw [disp (by rw [disp (by omega)];omega),disp (by omega)]
    simp only [Lookup.Buffers.stack] at hb ⊢
    omega
  · rintro a ha ⟨b,hb,eq⟩
    unfold atByte at eq
    have same : BitVec.ofNat 64 i + BitVec.ofNat 64 a = BitVec.ofNat 64 b := by bv_omega
    have e := congrArg BitVec.toNat same
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at e
    omega

theorem stillLoaded (yes : c.d.active) (r : Passed c s) (f : Closed c s t) :
    Holds t.mem.read c.d.entry (Linked.text os.profile) := by
  intro i hi
  have mem : c.d.code ∈ c.d.texts := by simp [Data.texts]
  exact (f _ (c.loans.noDelta yes mem (member (c.loans.text _ mem).1 hi))).trans (r.kept.loaded.code i hi)

theorem registerAtCall (h : Back c t es) (yes : c.d.active)
    (g : GPR) (hg : HeapAlloc.X86_64.preserved g) (ne : g ≠ .rbx) :
    (launchClose c t).regs.get g = c.s.regs.get g := by
  have reg := (writeRun c h yes.1 yes.2).2.2.1
  refine Eq.trans ?_ (highRegs c h g hg ne)
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  all_goals simp only [launchClose,forward,reasonArg,errorArg,requestArg,slotArg,reasoned,reg,
    gated,compared,found,tested,check,pair,Cpu.undefBit,Regs.get]

end Quic.OnClose.X86_64
