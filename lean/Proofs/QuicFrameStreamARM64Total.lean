import Proofs.QuicFrameStreamBaseline
import Proofs.QuicFrameStreamARM64Budget

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000

def shortTrace (a : Invocation os) :=
  (beforeLog a).map Observation.step ++ (abortLog a.b).map Observation.step

def prefixLog (a : Invocation os) := (beforeLog a ++ stageLog a.b) ++ issueLog a.b

def fullTrace (a : Invocation os) (es : List OnStreamFrame.Registered.Observation) :=
  (prefixLog a).map Observation.step ++ [.receiver es] ++ (finishLog a.b).map Observation.step

theorem abortComplete (e : Loaded load a) (o : Owned a.input)
    (bad : decoded a.input = none) :
    ∃ t, Completed (machine os) ⟨a,o⟩ t (shortTrace a) := by
  obtain ⟨s,p,prep⟩ := front e
  have short : Short a s := by
    rcases prep with sh|⟨h,d,_⟩
    · exact sh
    · have z := d.answer; rw [bad] at z; contradiction
  obtain ⟨t,run,done⟩ := abortRun e short
  obtain ⟨scope,sz⟩ := beforeSafe e
  have clear : expected o = ⟨view (original a) a.b.state,2,0,0⟩ := by
    unfold decoded at bad
    rw [expected,reference,bad]
    rfl
  have path := (Route.block (c := children a) p scope).append
    (.block run ((failLogScope e).append (exitLogScope e)))
  refine ⟨t,path,(congrArg some done.pc),⟨?_,?_,?_,?_⟩,done.frame.outside,done.abi,?_,?_⟩
  · change _ = BitVec.ofNat 64 (expected o).status
    rw [clear]
    exact done.status
  · change Outcome o (view (bytes t.mem) a.b.state)
    unfold Outcome
    rw [clear]
    intro i hi
    have addr : (a.b.state + BitVec.ofNat 64 i).toNat = a.b.state.toNat + i :=
      HeapAlloc.Registered.offset_nat (d := i) (w := 1) e.geometry.state hi (by decide)
    have same := done.view _ (.inr (.inl (HeapAlloc.Registered.offset_in e.geometry.state
      (a := a.b.state) (w := a.b.extent) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)))
    rw [addr] at same
    exact same
  · intro zero
    exact False.elim ((by decide : (2 : Address) ≠ 0) (done.status.symm.trans zero))
  · intro _ i hi
    have addr : (a.b.output + BitVec.ofNat 64 i).toNat = a.b.output.toNat + i :=
      HeapAlloc.Registered.offset_nat (d := i) (w := 1) e.geometry.answer hi (by decide)
    have same := done.view _ (.inr (.inr (.inl (HeapAlloc.Registered.offset_in e.geometry.answer
      (a := a.b.output) (w := 16) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi))))
    rw [addr] at same
    exact same
  · simp only [shortTrace,cost_append,cost_steps,abortLog,failLog,exitLog,
      List.length_append,List.length_cons,List.length_nil,budget]
    omega
  · intro h ok
    change decoded a.input = some h at ok
    rw [bad] at ok; contradiction

theorem prepareCall (e : Loaded load a) {h : Header} (ok : decoded a.input = some h) :
    ∃ s, Runs a (prefixLog a) a.initial s ∧ Looking a h s := by
  obtain ⟨s,p,prep⟩ := front e
  rcases prep with sh|⟨x,d,pc⟩
  · rw [sh.1] at ok; contradiction
  have eq := Option.some.inj (d.answer.symm.trans ok)
  subst x
  obtain ⟨u,r,c,pu⟩ := stageArgs e d pc
  obtain ⟨t,last,k⟩ := issue e c pu
  exact ⟨t,(p.append r).append last,k⟩

theorem receiverComplete (e : Loaded load a) (lease : Lease a) (o : Owned a.input) {h : Header}
    (pre : Runs a (prefixLog a) a.initial s) (k : Looking a h s)
    (ms : List SegmentAdd.Move) (plan : OnStreamFrame.Registered.Scheduled (snapshot e o k).owned ms) :
    ∃ t, Completed (machine os) ⟨a,o⟩ t (fullTrace a (childLog e o k ms)) := by
  obtain ⟨u,m,path,bound,ret,_,_,answer⟩ := child e lease o k ms plan
  obtain ⟨t,last,done,words⟩ := finish e (resumed e o k ret) k.answer answer
  obtain ⟨scope,sz⟩ := beforeSafe e
  have stage : Scoped os.profile a.b (stageLog a.b) :=
    (((countLogScope e).append (splitLogScope e)).append (fillLogScope e)).append (marshalLogScope e)
  have full := ((Route.block (c := children a) pre ((scope.append stage).append (issueLogScope e))).append path).append
    (.block last ((publishLogScope e).append (exitLogScope e)))
  refine ⟨t,full,(congrArg some done.pc),⟨?_,words.arena,?_,?_⟩,done.frame.outside,done.abi,?_,?_⟩
  · have ok := k.answer
    unfold decoded at ok
    change _ = BitVec.ofNat 64 (expected o).status
    rw [expected,reference,ok]
    exact done.status
  · intro _
    refine ⟨words.code,?_⟩
    have next := words.next
    unfold wordAt at next
    rw [e.geometry.answerWords.2.2.1] at next
    exact next
  · exact fun no => False.elim (no done.status)
  · change cost _ ≤ PeerStream.Registered.loopBudget o.layout 0 +
      9*o.layout.count + 1024 + (1600 * (2 * o.rx.length + 3) + 8*a.b.capacity)
    simp only [fullTrace,cost_append,cost_steps,cost_one,Observation.cost,prefixLog,stageLog,
      countLog,splitLog,fillLog,marshalLog,issueLog,finishLog,publishLog,exitLog,
      List.length_append,List.length_cons,List.length_nil]
    unfold allowance at bound
    omega
  · intro x ok
    have eq := Option.some.inj (ok.symm.trans k.answer)
    subst x
    exact ⟨_,snapshot e o k⟩

end Quic.FrameStream.ARM64
