import Proofs.QuicOnResetStreamX86Route
import Proofs.QuicOnResetStreamBaseline
import Expected.QuicOnResetStreamX86Machine


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def history (a : Invocation os) (log : List Event) :=
  (pushLog a.b ++ issueLog a.b).map Observation.step ++ [.peer (peerLog a)] ++
    branch a log ++ (exitLog a.b).map Observation.step

def plan (x : Entry os) (events : List Observation) :=
  ∃ log, Release x.call x.owned log ∧ events = history x.call log

theorem history_public {d : Invocation os} {o : Owned a.input} {j : Owned d.input}
    {xs ys} (x : Release a o xs) (y : Release d j ys) (pub : Public os.profile o j) :
    history a xs = history d ys := by
  have peer : peerLog a = peerLog d :=
    Quic.PeerStream.X86_64.history_public (a := template a) (d := template d) pub.directory
  have off : (resolved a.input).offset = (resolved d.input).offset := pub.directory.offset
  have ptr : pointer a.input = pointer d.input := by
    unfold pointer selected
    rw [off,pub.buffers]
  unfold history branch
  rw [peer,← off]
  by_cases z : (resolved a.input).offset = 0
  · rw [if_pos z,if_pos z,pub.buffers]
  rw [if_neg z,if_neg z]
  have mask : already a.input = already d.input := pub.reset z
  unfold location
  rw [ptr,← mask]
  by_cases bit : already a.input = true
  · rw [if_pos bit,if_pos bit,pub.buffers]
  rw [if_neg bit,if_neg bit]
  have active : checkSize (resolved a.input) :=
    ⟨z,show already a.input = false by simpa using bit⟩
  obtain ⟨state,sz⟩ := pub.limits active
  have owner : connection a.input = connection d.input := by
    unfold connection conn
    rw [pub.directory.layout,pub.buffers]
  have keys : limitKey a.input os.profile = limitKey d.input os.profile := by
    unfold limitKey limitBuffers conn
    rw [state,sz,ptr,owner,pub.buffers]
  have err : creditError a.input = creditError d.input := by
    unfold creditError creditResult limits conn
    rw [state,sz]
  have traces : creditTrace a = creditTrace d := by
    unfold creditTrace
    rw [keys]
  unfold validation
  rw [← err,traces]
  by_cases ok : creditError a.input = 0#64
  · have yes : accepted (resolved a.input) (conn a.input) a.input.size :=
      ⟨active,(credit_zero a.input).mp ok⟩
    have good : accepted (resolved d.input) (conn d.input) d.input.size :=
      ⟨⟨by rw [← off]; exact z,show already d.input = false by rw [← mask]; simpa using bit⟩,
       (credit_zero d.input).mp (err.symm.trans ok)⟩
    rw [if_pos ok,if_pos ok,changes,changes,ptr,owner,pub.buffers,
      (x yes).1.unique (y good).1 (pub.queues yes)]
  rw [if_neg ok,if_neg ok,pub.buffers]

theorem budgetOK (a : Invocation os) (o : Owned a.input) {log : List Event} (x : Release a o log)
    (bound : PeerStream.Registered.cost (peerLog a) ≤
      PeerStream.Registered.loopBudget a.input.peer.layout 0 + 9*a.input.peer.layout.count + 192) :
    cost (history a log) ≤ budget (machine os) ⟨a,o⟩ := by
  have lim := creditBound a
  have charge : cost (branch a log) ≤ 128 + 2424 * o.rx.length := by
    unfold branch
    by_cases z : (resolved a.input).offset = 0
    · rw [if_pos z,List.append_nil,cost_steps]
      simp [checkLog] <;> omega
    rw [if_neg z]
    by_cases bit : already a.input = true
    · rw [if_pos bit,List.append_nil,cost_append,cost_steps,cost_steps]
      simp [checkLog,guardLog] <;> omega
    rw [if_neg bit,validation]
    by_cases ok : creditError a.input = 0#64
    · have fit := (x ⟨⟨z,show already a.input = false by simpa using bit⟩,
        (credit_zero a.input).mp ok⟩).2
      rw [if_pos ok,changes]
      simp only [cost_append,cost_steps,cost_one,Observation.cost,checkLog,guardLog,prepareLog,
        decisionLog,setLog,reloadLog,peerCodeLog,chargeLog,sizeStoreLog,signalLog,dropLog,
        List.length_append,List.length_cons,List.length_nil]
      omega
    rw [if_neg ok,List.append_nil]
    simp only [cost_append,cost_steps,cost_one,Observation.cost,checkLog,guardLog,prepareLog,
      decisionLog,List.length_cons,List.length_nil]
    omega
  change cost _ ≤ PeerStream.Registered.loopBudget a.input.peer.layout 0 +
    9*a.input.peer.layout.count + 384 + 2424 * o.rx.length
  simp only [history,cost_append,cost_steps,cost_one,Observation.cost,List.length_append,
    pushLog,issueLog,exitLog,List.length_cons,List.length_nil]
  omega

theorem total (e : Loaded load a) (lease : Lease a) (drop : DropLease a)
    (limits : LimitLease a) (o : Owned a.input) :
    ∃ t es, Completed (machine os) ⟨a,o⟩ t es ∧ plan ⟨a,o⟩ es := by
  obtain ⟨u,save,pushed⟩ := push_all e
  obtain ⟨v,call,look⟩ := issue e pushed
  obtain ⟨w,m,peer,bound,done,h⟩ := child e lease look
  obtain ⟨z,route,x,release,answer⟩ := handle e drop limits o (resumed e look done) h
  obtain ⟨t,back,ret,mem⟩ := restore_exit e answer.exit.base answer.exit.pc answer.exit.status
  have enter : Route engine os.profile a.b (children a)
      ((pushLog a.b ++ issueLog a.b).map Observation.step) a.initial v :=
    .block (save.append call) ((pushLogScope e).append (issueLogScope e))
  have path := ((enter.append peer).append x).append (.block back (exitLogScope e))
  have same : Outcome a.input o (view (bytes t.mem) a.b.state) := by rw [mem]; exact answer.state
  have code := answer.code
  have offset := answer.offset
  rw [← mem] at code offset
  refine ⟨t,history a route,⟨path,congrArg some ret.pc,
    ⟨ret.status,same,?_,?_⟩,ret.frame.outside,ret.abi,budgetOK a o release bound⟩,route,release,rfl⟩
  · unfold outputWord
    rw [Nat.add_zero]
    exact code
  · unfold wordAt at offset
    rw [e.geometry.answerWords.2.2.1] at offset
    exact offset

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) plan deterministic
  · intro l a h
    exact ⟨h.1.geometry,h.2.1.create.heap⟩
  · intro l a h
    exact total h.1 h.2.1 h.2.2.1 h.2.2.2 a.owned
  · intro l a es l' d fs _ _ x y pub
    obtain ⟨xs,left,rfl⟩ := x
    obtain ⟨ys,right,rfl⟩ := y
    exact history_public left right pub

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.OnResetStream.X86_64
