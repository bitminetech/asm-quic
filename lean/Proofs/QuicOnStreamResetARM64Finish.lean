import Proofs.QuicOnStreamResetARM64Exit


namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.Lookup.ARM64 (reg)
variable (c)


open Quic.HeapFree.Registered (Event)
set_option linter.unusedSimpArgs false

def before (xs : List Obs) := (setup c.d ++ xs) ++ testTrace c

theorem spec (r : Returning c t s) :
    Frame c (finish c s) ∧ Gives (model os) c (finish c s) := by
  refine ⟨⟨r.kept.outside,r.kept.perm⟩,?_,r.output⟩
  exact congrArg some r.status

theorem bound (h : Back c t es) :
    (before c es ++ sendTrace c).length + (ending c).length ≤ limit os.profile ∧
    (before c es ++ ending c).length + 0 ≤ limit os.profile := by
  have small : es.length ≤ Lookup.limit os.profile .stream := h.run.bound
  have n : (Linked.offsets os.profile).length = 18 := by cases os <;> rfl
  simp only [limit,n,before,setup,testTrace,sendTrace,ending,List.length_append,
    List.length_cons,List.length_nil,List.length_map]
  omega

theorem staleTrace (xs : List Obs) (z : c.d.d.v.answer = 0) :
    Trace.mk (before c xs ++ ending c) [] [] = recorded (model os) c.d xs [] := by
  change _ = trace c.d.entry c.d.base c.d.d.v.answer xs []
  simp only [before,setup,testTrace,ending,trace,z,if_true,List.append_assoc]

theorem liveTrace (xs : List Obs) (ys : List Event) (z : c.d.d.v.answer ≠ 0) :
    Trace.mk (before c xs ++ sendTrace c) ys (ending c) = recorded (model os) c.d xs ys := by
  change _ = trace c.d.entry c.d.base c.d.d.v.answer xs ys
  simp only [before,setup,testTrace,sendTrace,ending,trace,if_neg z,List.append_assoc]

theorem total (os : OS) : Total (model os) := by
  intro arg
  let c : Call os := arg
  obtain ⟨t,xs,h⟩ := entered (ready c)
  have test := testRun c h
  have pre : Route c c.s (before c xs) (tested c t) :=
    .append (.append (setupRun c) h.path) test
  by_cases z : c.d.d.v.answer = 0
  · have r := staleReturn c h z
    obtain ⟨path,abi⟩ := exitRun c h r
    have full := pre.append path
    have final := spec c r
    refine ⟨finish c (tested c t),⟨before c xs ++ ending c,[],[]⟩,
      ⟨_,⟨full.first,Or.inl abi.2.1⟩,Or.inl ⟨abi.2.1,rfl⟩⟩,Or.inl ⟨full,rfl,rfl⟩,
      ⟨xs,[],h.nested,Or.inl ⟨z,rfl⟩,staleTrace c xs z⟩,
      ⟨(bound c h).2,Nat.zero_le _⟩,abi,final.1,final.2⟩
  · obtain ⟨path,arrive⟩ := sendRun c h z
    obtain ⟨ys,u,v⟩ := visit c h z arrive
    have r := liveReturn c h v
    obtain ⟨post,abi⟩ := exitRun c h r
    have first := pre.append path
    have final := spec c r
    obtain ⟨i,initial,args,ready,ran,calls,live,key⟩ := v.proof
    have actual : Route c c.s (before c xs ++ sendTrace c) i.initial := by rw [initial];exact first
    refine ⟨finish c u,⟨before c xs ++ sendTrace c,ys,ending c⟩,
      ⟨_,⟨first.first,Or.inr arrive.pc⟩,Or.inr ⟨arrive.pc,ys,u,⟨v.steps,v.pc⟩,
        ⟨post.first,Or.inl abi.2.1⟩,abi.2.1⟩⟩,
      Or.inr ⟨i,u,actual,args,ready,ran,calls,post⟩,
      ⟨xs,ys,h.nested,Or.inr ⟨live,i,u,i.caller,ready,ran,key⟩,liveTrace c xs ys z⟩,
      ⟨(bound c h).1,v.bound⟩,abi,final.1,final.2⟩

theorem unique (os : OS) : Unique (model os) := by
  intro arg s xs t ys u a b
  let c : Call os := arg
  cases os
  · exact (StreamResetLocal.ARM64.complete_unique (os := .linux) c.loans.geometry a.1 b.1 a.2 b.2).2
  · exact (StreamResetLocal.ARM64.complete_unique (os := .windows) c.loans.geometry a.1 b.1 a.2 b.2).2
  · exact (StreamResetLocal.ARM64.complete_unique (os := .macos) c.loans.geometry a.1 b.1 a.2 b.2).2

theorem separate (os : OS) : Separate (model os) := by
  intro arg s ret start
  let c : Call os := arg
  exact c.loans.resetNotReturn (ret.symm.trans start)

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (model os)) :=
  baseline _ (Lookup.ARM64.equal os .stream) (by cases os <;> rfl)
    (StreamResetLocal.ARM64.implements (station os)) (unique os) (separate os) (total os)

end Quic.OnStreamReset.ARM64
