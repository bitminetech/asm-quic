import Proofs.QuicStreamNewRISCV64Scope

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

open Quic.Put24.Contract (Profile)
variable {profile : Profile} {p : Buffers} {l : Layout}

theorem start_scope (g : Geometry profile p) (sz : Sizes profile p) (room : Room p l) :
    Scoped profile p (startLog p) :=
  (pushLog_scope g sz).append ((connectLog_scope g sz).append
    ((tableLog_scope g sz room).append ((strideLog_scope g sz).append (allocLog_scope g sz))))

theorem initialized_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) (pending : Bool) :
    Scoped profile p (initialized p l i pending) := by
  have optoriLog : Scoped profile p (if pending then oriLog p else []) := by
    split
    · exact (oriLog_scope g sz)
    · exact Scoped.empty
  have optpendingLog : Scoped profile p (if pending then pendingLog p l else []) := by
    split
    · exact (pendingLog_scope g sz room)
    · exact Scoped.empty
  exact ((((((((((((((((((((pointerLog_scope g sz).append
    (((connStageLog_scope g sz).append
    (connCall_scope g sz)).append
    (connLog_scope g sz room))).append
    (ownerLog_scope g sz room ok)).append
    (generationLog_scope g sz room ok)).append
    (identityLog_scope g sz room ok)).append
    (tagLog_scope g sz room ok)).append
    (prepareLog_scope g sz room ok)).append
    (flagsTestLog_scope g sz)).append
    optoriLog).append
    (flagsLog_scope g sz room ok)).append
    (finalSizeLog_scope g sz room ok)).append
    (receiveLog_scope g sz room ok)).append
    (directLog_scope g sz room ok)).append
    (creditTestLog_scope g sz)).append
    optpendingLog).append
    (creditLog_scope g sz room ok)).append
    (priorLog_scope g sz room ok)).append
    ((relativeLog_scope g sz).append
    (((indexStageLog_scope g sz).append
    (indexCall_scope g sz)).append
    (indexLog_scope g sz room)))).append
    (publishLog_scope g sz room)).append
    ((successLog_scope g sz).append
    (exitLog_scope g sz)))

def afterBranch (p : Buffers) (l : Layout) (pending : Bool) (pick : Option Nat) :=
  match pick with
  | none => exitLog p
  | some d => initialized p l (d / StreamAt.stride) pending

def trace (x : Public) :=
  startLog x.buffers ++ allocationLog x.buffers x.layout x.choice ++
    (branchLog x.buffers ++ afterBranch x.buffers x.layout x.pending x.choice)

theorem wrapper_bound (p : Buffers) (l : Layout) (pending : Bool) (pick : Option Nat) :
    (startLog p).length + (branchLog p).length +
      (afterBranch p l pending pick).length ≤ 200 := by
  cases pick <;> cases pending <;> simp only [afterBranch,initialized,startLog,connEvents,indexEvents,List.length_append,allocLog,branchLog,prepareLog,flagsTestLog,creditTestLog,connLog,connectLog,pushLog,exitLog,successLog,identityLog,tagLog,oriLog,flagsLog,finalSizeLog,receiveLog,pointerLog,ownerLog,generationLog,connStageLog,indexStageLog,directLog,pendingLog,creditLog,priorLog,relativeLog,publishLog,connCall,indexCall,strideLog,indexLog,tableLog,List.length_cons,List.length_nil,Bool.false_eq_true,if_true,if_false] <;> decide

theorem finish_path (e : Loaded load a) (k : Allocated a s) :
    ∃ t, Runs a (branchLog (buffers a) ++ afterBranch (buffers a) a.input.layout
      ((StreamNew.decode (request a)).pending) (selected a.input.layout (original a))) s t ∧
      Done a (result a.input.layout (original a) (request a)) t ∧
      Scoped .linuxRV (buffers a) (branchLog (buffers a) ++ afterBranch (buffers a) a.input.layout
        ((StreamNew.decode (request a)).pending) (selected a.input.layout (original a))) := by
  have branch := branchLog_scope e.geometry (sizes (buffers a))
  cases pick : selected a.input.layout (original a) with
  | none =>
    obtain ⟨t,path,done⟩ := exhausted_exit e k pick
    exact ⟨t,path,done,branch.append (exitLog_scope e.geometry (sizes (buffers a)))⟩
  | some d =>
    obtain ⟨i,rfl,ok,_⟩ := first pick
    obtain ⟨u,path,chosen⟩ := chosen_slot e k pick
    obtain ⟨t,rest,done⟩ := initialized_exit e ok pick chosen
    simp only [afterBranch,Nat.mul_div_cancel _ (by decide : 0 < StreamAt.stride)]
    have room := Resources.room (p := buffers a) a.input
    exact ⟨t,path.append rest,done,branch.append (initialized_scope e.geometry (sizes (buffers a)) room ok _)⟩

end Quic.StreamNew.RISCV64
