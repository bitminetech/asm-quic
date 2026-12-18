import Proofs.QuicOnMaxStreamDataARM64Scope
import Proofs.QuicOnMaxStreamDataBaseline
import Expected.QuicOnMaxStreamDataARM64Machine


namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def creditLog (a : Invocation os) :=
  if (resolved a.input).offset = 0 then [] else raiseLog a.b (location a.input)

def history (a : Invocation os) :=
  (pushLog a.b ++ issueLog a.b).map Observation.step ++ [.peer (peerLog a)] ++
    (checkLog a.b ++ creditLog a).map Observation.step ++ (exitLog a.b).map Observation.step

theorem history_public {d : Invocation os} (pub : Public a.input d.input) :
    history a = history d := by
  have peer : peerLog a = peerLog d :=
    Quic.PeerStream.ARM64.history_public (a := template a) (d := template d) pub.directory
  have off : (resolved a.input).offset = (resolved d.input).offset := pub.directory.offset
  simp only [history,peer,creditLog,location,selected,off,pub.buffers]

theorem decision (e : Loaded load a) (c : Resumed a s) (h : Resolved a s) :
    ∃ t, Runs a (checkLog a.b ++ creditLog a) s t ∧ Updated a t := by
  obtain ⟨u,path,r,mem⟩ := test e c h
  have res : Resolved a u := by
    constructor <;> rw [mem]
    · exact h.arena
    · exact h.code
    · exact h.offset
  unfold destination at r
  unfold creditLog
  by_cases z : (resolved a.input).offset = 0
  · rw [if_pos z,List.append_nil]
    rw [if_pos z] at r
    exact ⟨u,path,bypass res r z⟩
  · rw [if_neg z]
    rw [if_neg z] at r
    obtain ⟨t,step,done⟩ := raise_credit e res r z
    exact ⟨t,path.append step,done⟩

theorem creditScope (e : Loaded load a) : Scoped os.profile a.b (creditLog a) := by
  unfold creditLog
  split
  · exact Scoped.empty
  · next nz => exact raiseLogScope e nz

theorem budget (a : Invocation os) (bound : PeerStream.Registered.cost (peerLog a) ≤
    PeerStream.Registered.loopBudget a.input.peer.layout 0 + 9*a.input.peer.layout.count + 192) :
    cost (history a) ≤ PeerStream.Registered.loopBudget a.input.peer.layout 0 +
      9*a.input.peer.layout.count + 240 := by
  have len : (creditLog a).length ≤ 8 := by
    unfold creditLog
    split <;> simp [raiseLog]
  simp only [history,cost_append,cost_steps,cost_one,Observation.cost,List.length_append,
    pushLog,issueLog,checkLog,exitLog,List.length_cons,List.length_nil]
  omega

theorem total (e : Loaded load a) (lease : Lease a) :
    ∃ t es, Completed (machine os) a t es ∧ es = history a := by
  obtain ⟨u,save,pushed⟩ := push_all e
  obtain ⟨v,call,look⟩ := issue e pushed
  obtain ⟨w,m,peer,bound,done,h⟩ := child e lease look
  obtain ⟨z,applyLimit,updated⟩ := decision e (resumed e look done) h
  obtain ⟨t,back,ret,mem⟩ := restore_exit e updated.base updated.pc updated.status
  have enter : Route engine os.profile a.b (children a)
      ((pushLog a.b ++ issueLog a.b).map Observation.step) a.initial v :=
    .block (save.append call) ((pushLogScope e).append (issueLogScope e))
  have path := ((enter.append peer).append (.block applyLimit
    ((checkLogScope e).append (creditScope e)))).append (.block back (exitLogScope e))
  have same : PeerStream.Registered.Agree a.b.extent (view (bytes t.mem) a.b.state)
      (expected a.input).arena := by rw [mem]; exact updated.arena
  have code := updated.code
  have offset := updated.offset
  rw [← mem] at code offset
  refine ⟨t,history a,⟨path,congrArg some ret.pc,
    ⟨ret.status,same,?_,?_,validActual a.input same⟩,
    ret.frame.outside,ret.abi,budget a bound⟩,rfl⟩
  · unfold outputWord
    rw [Nat.add_zero]
    exact code
  · unfold wordAt at offset
    rw [e.geometry.answerWords.2.2.1] at offset
    exact offset

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) (fun a es => es = history a) deterministic
  · intro l a h
    exact ⟨h.1.geometry,h.2.create.heap⟩
  · intro l a h
    exact total h.1 h.2
  · intro l a es l' d fs _ _ x y pub
    exact x.trans ((history_public pub).trans y.symm)

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.OnMaxStreamData.ARM64
