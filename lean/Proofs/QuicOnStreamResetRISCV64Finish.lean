import Proofs.QuicOnStreamResetRISCV64Exit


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
set_option maxHeartbeats 3500000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)

open Quic.HeapFree.Registered (Event)
set_option linter.unusedSimpArgs false

def before (xs : List Obs) := (beginning c ++ xs) ++ testTrace c

theorem spec (r : Returning c s) :
    Frame c (finish c s) ∧ Gives model c (finish c s) := by
  refine ⟨r.kept.outside,?_,r.output⟩
  change (finish c s).regs.get? .x10 = some 0
  simp (disch := decide) only [finish,unwind,restore,write,phase,setReg,read_put_other,r.status]

theorem bound (h : Back c t es) :
    (before c es ++ sendTrace c).length + (ending c).length ≤ limit .linuxRV ∧
    (before c es ++ ending c).length + 0 ≤ limit .linuxRV := by
  have small : es.length ≤ Lookup.limit .linuxRV .stream := h.run.bound
  have n : (Linked.offsets .linuxRV).length = 19 := rfl
  simp only [limit,n,before,beginning,testTrace,sendTrace,ending,List.length_append,
    List.length_cons,List.length_nil,List.length_map]
  omega

theorem staleTrace (xs : List Obs) (z : c.g.d.d.v.answer = 0) :
    Trace.mk (before c xs ++ ending c) [] [] = recorded model c.g.d xs [] := by
  change _ = trace c.g.d.entry c.g.d.base c.g.d.d.v.answer xs []
  simp only [before,beginning,testTrace,ending,trace,z,if_true,List.append_assoc,List.map_cons,List.map_nil,ev,event]

theorem liveTrace (xs : List Obs) (ys : List Event) (z : c.g.d.d.v.answer ≠ 0) :
    Trace.mk (before c xs ++ sendTrace c) ys (ending c) = recorded model c.g.d xs ys := by
  change _ = trace c.g.d.entry c.g.d.base c.g.d.d.v.answer xs ys
  simp only [before,beginning,testTrace,sendTrace,ending,trace,if_neg z,List.append_assoc,List.map_cons,List.map_nil,ev,event]

theorem total : Total model := by
  intro arg
  let c : Call := arg
  obtain ⟨t,xs,h⟩ := entered c
  obtain ⟨p,test⟩ := testRun c h
  have pre : Route c c.g.s (before c xs) p :=
    .append (.append (setupRun c).1 h.path) test.path
  by_cases z : c.g.d.d.v.answer = 0
  · have r := staleReturn c h test z
    obtain ⟨path,abi⟩ := exitRun c r
    have full := pre.append path
    have final := spec c r
    refine ⟨finish c p,⟨before c xs ++ ending c,[],[]⟩,
      ⟨_,⟨full.first,Or.inl abi.1⟩,Or.inl ⟨abi.1,rfl⟩⟩,Or.inl ⟨full,rfl,rfl⟩,
      ⟨xs,[],h.nested,Or.inl ⟨z,rfl⟩,staleTrace c xs z⟩,
      ⟨(bound c h).2,Nat.zero_le _⟩,abi,final.1,final.2⟩
  · obtain ⟨path,kept,arrive⟩ := sendRun c h test z
    obtain ⟨ys,u,v⟩ := visit c h test z arrive
    have r := liveReturn c h test kept arrive v
    obtain ⟨post,abi⟩ := exitRun c r
    have first := pre.append path
    have final := spec c r
    obtain ⟨i,initial,args,physical,footprint,ready,ran,calls,live,key⟩ := v.proof
    have actual : Route c c.g.s (before c xs ++ sendTrace c) i.initial := by rw [initial];exact first
    refine ⟨finish c u,⟨before c xs ++ sendTrace c,ys,ending c⟩,
      ⟨_,⟨first.first,Or.inr arrive.pc⟩,Or.inr ⟨arrive.pc,ys,u,⟨v.steps,v.pc⟩,
        ⟨post.first,Or.inl abi.1⟩,abi.1⟩⟩,
      Or.inr ⟨i,u,actual,args,physical,footprint,ready,ran,calls,post⟩,
      ⟨xs,ys,h.nested,Or.inr ⟨live,i,(i,u),i.caller,ready,ran,key⟩,liveTrace c xs ys z⟩,
      ⟨(bound c h).1,v.bound⟩,abi,final.1,final.2⟩

theorem unique : Unique model := by
  intro arg s xs t ys u a b
  let c : Call := arg
  exact (StreamResetLocal.RISCV64.complete_unique c.grants.loans.geometry a.1 b.1 a.2 b.2).2

theorem separate : Separate model := by
  intro arg s ret start
  let c : Call := arg
  exact c.grants.loans.resetNotReturn (Option.some.inj (ret.symm.trans start))

theorem equal : Quic.Baseline.Equal (requirements model) :=
  baseline _ (Lookup.RVBody.equal .stream) (by rfl)
    (StreamResetLocal.RISCV64.implements) (unique) (separate) (total)

end Quic.OnStreamReset.RVBody
