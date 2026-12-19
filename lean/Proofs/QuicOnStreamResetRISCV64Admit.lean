import Proofs.QuicOnStreamResetRISCV64Freeze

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

theorem imageLoaded :
    Lookup.Loaded (adjusted c.g (launch c)).d (mapping c.g (launch c)).byteAt := by
  have loaded : Loaded c.g.d (mapping c.g (launch c)).byteAt := by
    have eq {r : Region} (en : r ∈ c.g.d.texts) {bs : List UInt8}
        (size : bs.length = r.size) (old : Holds (mapping c.g c.g.s).byteAt r.base bs) :
        Holds (mapping c.g (launch c)).byteAt r.base bs := by
      intro i hi
      have hit := member (i := i) (c.grants.loans.text r en).1 (size ▸ hi)
      exact (byteEq c (.inl (c.grants.code _ (List.mem_cons_of_mem _ en) _ hit))).trans (old i hi)
    exact ⟨eq (r := c.g.d.incoming) (by simp [Data.texts]) rfl c.grants.image.source,
      eq (r := c.g.d.code) (by simp [Data.texts]) rfl c.grants.image.code,
      eq (r := c.g.d.d.b.code .linuxRV .stream) (by simp [Data.texts]) rfl c.grants.image.child,
      eq (r := c.g.d.d.b.callee .linuxRV) (by simp [Data.texts]) rfl c.grants.image.slot⟩
  have child := childImage c.g.d _ loaded
  exact ⟨child.setup,child.caller,child.child⟩

theorem outputEq : c.g.d.d.b.output = c.g.d.base := by
  rw [c.grants.loans.out]
  exact BitVec.add_zero _

theorem admit : Lookup.RVBody.Platform (adjusted c.g (launch c)) := by
  refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,imageLoaded c,?_,?_,?_,rfl,
    fun s h => c.grants.controls s (childStable c h),
    fun s h => c.grants.translation s (childStable c h),childCode c,
    fun s h => c.grants.lookupFetch s (childStable c h),
    fun s h => c.grants.childFetch s (childStable c h),
    fun v ok => c.grants.writeInjective v (childScope c v ok).1,
    fun v ok => c.grants.writeLinear v (childScope c v ok).1,
    fun v ok => stackFrozen c v (childScope c v ok).1 (childScope c v ok).2,
    fun s h v n ok => c.grants.loads s (childStable c h) v n (.inl ok),
    fun s h v ok => c.grants.stores s (childStable c h) v (childScope c v ok).1,
    fun s h => c.grants.ordinary s (childStable c h),fun s h => c.grants.protectedWrite s (childStable c h)⟩
  case refine_6 => exact (wordEq c c.g.d.d.tableWord.1).trans c.grants.table
  case refine_7 => exact (wordEq c c.g.d.d.countWord.1).trans c.grants.count
  case refine_8 =>
    refine Eq.trans ?_ c.grants.handle
    apply viewEq (mapping c.g (launch c)) _ c.g.d.d.b.handle 8
    intro i hi
    exact byteEq c (childCode c c.g.d.d.b.input (by simp) _ (member c.g.d.d.valid.handle hi))
  all_goals
    simp (disch := decide) only [adjusted,Data.adjusted,launch,outArg,handleArg,spill,
      stateArg,eventArg,parked,saved,start,write,phase,setReg,wordRegs,read_put,read_put_other,
      c.g.d.handle,outputEq c]
  all_goals rfl

def child : Child := ⟨adjusted c.g (launch c),admit c⟩
theorem entered : ∃ t es, Ran c (child c) t es := invoke _ (same c) rfl

end Quic.OnStreamReset.RVBody
