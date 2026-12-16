import Proofs.QuicOnStreamResetRISCV64Setup
import Proofs.QuicOnStreamResetUntouched

noncomputable section
namespace Quic.OnStreamReset.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (wordRegs)
variable (c : Call)

theorem stackFrozen (v : Address) (ok : canWrite c.g v) (fit : inside c.g.d.frame v 8)
    (i : Nat) (hi : i < 8) : ¬ frozen c.g (c.g.physical (atByte v i)).toNat := by
  rintro (code | ⟨a,ram,same⟩)
  · exact c.grants.writesApart v ok i hi code
  · have eq := c.grants.writeInjective v ok a i hi (BitVec.eq_of_toNat_eq same)
    apply c.grants.loans.cleanRAM ram
    rw [← eq]
    have valid := c.grants.loans.frameIn.1
    unfold inside at fit
    unfold Region.Valid at valid
    unfold Region.Contains
    rw [disp (by omega)]
    omega

theorem frozenPatch (s : RAMMachine) (v x : Address) (ok : canWrite c.g v) (fit : inside c.g.d.frame v 8)
    {i : Nat} (hi : frozen c.g i) :
    (patchWord s (c.g.physical v) x).mem[i]? = s.mem[i]? := by
  apply patchWord_outside
  intro j hj eq
  apply stackFrozen c v ok fit j hj
  rw [c.grants.writeLinear v ok j hj]
  exact eq ▸ hi

theorem frozenLaunch (i : Nat) (hi : frozen c.g i) : c.g.s.mem[i]? = (launch c).mem[i]? := by
  have a := frozenPatch c (phase c (stateArg c) 12) (c.g.d.base+8) c.g.d.d.b.state
    (high c).1 (high c).2 hi
  have b := frozenPatch c (phase c (start c) 4) (c.g.d.base+24) c.g.d.ret
    (top c).1 (top c).2 hi
  have parkedEq := frozenPatch c (phase c (saved c) 6) (c.g.d.base+16) c.g.d.event
    (middle c).1 (middle c).2 hi
  exact b.symm.trans (parkedEq.symm.trans a.symm)

theorem childStable (h : Lookup.RVBody.stable (adjusted c.g (launch c)) s) : stable c.g s :=
  ⟨fun r no x y => ((setupRun c).2.st.1 r no x y).trans (h.1 r (fun q => no (.inl q)) x y),
    (fun i hi => (frozenLaunch c i (.inl hi)).trans (h.2 i (.inl hi))),
    (setupRun c).2.retains.trans h.retains⟩

theorem childScope (v : Address) (ok : Lookup.RVBody.canWrite c.g.d.d.b v) :
    canWrite c.g v ∧ inside c.g.d.frame v 8 := by
  have fit : inside c.g.d.frame v 8 := by
    rcases ok.2 with x | x
    · exact ⟨Nat.le_trans c.grants.loans.outputIn.2.1 x.1,Nat.le_trans x.2 c.grants.loans.outputIn.2.2⟩
    · exact ⟨Nat.le_trans c.grants.loans.privateIn.2.1 x.1,Nat.le_trans x.2 c.grants.loans.privateIn.2.2⟩
  exact ⟨⟨ok.1,.inl fit⟩,fit⟩

theorem childCode (r : Region)
    (inScope : r ∈ [c.g.d.d.b.code .linuxRV .stream,c.g.d.d.b.callee .linuxRV,
      c.g.d.d.b.ram,c.g.d.d.b.input]) (v : Address) (hit : r.Contains v) :
    frozen c.g (c.g.physical v).toNat := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inScope
  rcases inScope with rfl | rfl | rfl | rfl
  · exact .inl (c.grants.code _ (by simp [Data.texts]) _ hit)
  · exact .inl (c.grants.code _ (by simp [Data.texts]) _ hit)
  · exact .inr ⟨_,hit,rfl⟩
  · exact .inl (c.grants.code _ (by simp) _ (c.grants.loans.inEvent.sub hit))

theorem byteEq {v : Address} (hv : frozen c.g (c.g.physical v).toNat) :
    (mapping c.g (launch c)).byteAt v = (mapping c.g c.g.s).byteAt v := by
  simp only [mapping,resident,Lookup.RVBody.mapping,mappedRead,frozenLaunch c _ hv]

theorem wordEq {v : Address} (hv : Within ⟨v,8⟩ c.g.d.d.b.ram) :
    mappedBytes (mapping c.g (launch c)) v 8 = mappedBytes (mapping c.g c.g.s) v 8 :=
  viewEq _ _ _ _ (fun _ hi => byteEq c (.inr ⟨_,hv.sub (member hv.1 hi),rfl⟩))

theorem same : Lookup.Public c.g.d.d (adjusted c.g (launch c)).d := by
  have eq (yes : c.g.d.d.v.valid) :
      c.g.d.d.v.header c.g.d.d.v.offset =
        Slot.RISCV64.project (mapping c.g (launch c)) (slotArgs c.g) c.g.d.d.v.offset := by
    rw [c.grants.headers]
    have fit := (Lookup.candidateWithin c.g.d.d yes).1
    have rd (j : Nat) (hj : j+4 ≤ 8) :
        mappedBytes (mapping c.g (launch c)) (atByte (c.g.d.d.b.state+c.g.d.d.v.offset) j) 4 =
          mappedBytes (mapping c.g c.g.s) (atByte (c.g.d.d.b.state+c.g.d.d.v.offset) j) 4 := by
      apply viewEq
      intro i hi
      unfold atByte
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact byteEq c (.inr ⟨_,fit.sub (member (i := j + i) fit.1 (by change j + i < 8;omega)),rfl⟩)
    unfold Slot.RISCV64.project
    congr 1
    · simpa [atByte,slotArgs,Lookup.RVBody.args,resident] using (rd 0 (by decide)).symm
    · exact (rd 4 (by decide)).symm
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun yes => congrArg Slot.Header.generation (eq yes),
    fun yes _ => congrArg Slot.Header.inUse (eq yes)⟩

end Quic.OnStreamReset.RVBody
