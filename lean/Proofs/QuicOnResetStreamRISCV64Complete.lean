import Proofs.QuicOnResetStreamRISCV64Route
import Proofs.QuicOnResetStreamBaseline
import Expected.QuicOnResetStreamRISCV64Machine


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def history (a : Invocation) (log : List Event) :=
  (pushLog a.b ++ issueLog a.b).map Observation.step ++ [.peer (peerLog a)] ++
    branch a log ++ (exitLog a.b).map Observation.step

def plan (x : Entry) (events : List Observation) :=
  ∃ log, Release x.call x.owned log ∧ events = history x.call log

theorem history_public {d : Invocation} {o : Owned a.input} {j : Owned d.input}
    {xs ys} {l : Load .linuxRV} (e : Loaded load a) (f : Loaded l d)
    (x : Release a o xs) (y : Release d j ys) (pub : Public .linuxRV o j) :
    history a xs = history d ys := by
  have peer : peerLog a = peerLog d :=
    Quic.PeerStream.RISCV64.history_public (a := template a) (d := template d) pub.directory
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
  have keys : limitKey a.input .linuxRV = limitKey d.input .linuxRV := by
    unfold limitKey limitBuffers conn
    rw [state,sz,ptr,owner,pub.buffers]
  have err : creditError a.input = creditError d.input := by
    unfold creditError creditResult limits conn
    rw [state,sz]
  have traces : creditTrace a = creditTrace d := by
    unfold creditTrace
    rw [keys]
    have loc : a.calls.limits.actualEntry = d.calls.limits.actualEntry :=
      e.located.limits.symm.trans ((congrArg Buffers.limitsEntry pub.buffers).trans f.located.limits)
    unfold Quic.RxLimits.RISCV64.trace
    apply List.map_congr_left
    intro i _
    simp only [Quic.RxLimits.RISCV64.expectedObservation,Quic.RxLimits.RISCV64.Action.obs,loc]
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

theorem budgetOK (a : Invocation) (o : Owned a.input) {log : List Event} (x : Release a o log)
    (bound : PeerStream.Registered.cost (peerLog a) ≤
      PeerStream.Registered.loopBudget a.input.peer.layout 0 + 9*a.input.peer.layout.count + 192) :
    cost (history a log) ≤ budget machine ⟨a,o⟩ := by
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
        decisionLog,setLog,peerCodeLog,chargeLog,sizeStoreLog,signalLog,dropLog,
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
    ∃ t es, Completed machine ⟨a,o⟩ t es ∧ plan ⟨a,o⟩ es := by
  obtain ⟨u,save,pushed⟩ := push_all e
  obtain ⟨v,call,look⟩ := issue e pushed
  obtain ⟨w,m,peer,bound,done,h⟩ := child e lease look
  obtain ⟨z,route,x,release,answer⟩ := handle e drop limits o (resumed e look done) h
  obtain ⟨t,back,ret,mem⟩ := restore_exit e answer.exit.base answer.exit.pc answer.exit.status
  have enter : Route engine .linuxRV a.b (children a)
      ((pushLog a.b ++ issueLog a.b).map Observation.step) a.initial v :=
    .block (save.append call) ((pushLogScope e).append (issueLogScope e))
  have path := ((enter.append peer).append x).append (.block back (exitLogScope e))
  have same : Outcome a.input o (view (bytes a t) a.b.state) := by rw [mem]; exact answer.state
  have code := answer.code
  have offset := answer.offset
  rw [← mem] at code offset
  refine ⟨t,history a route,⟨path,ret.pc,
    ⟨ret.status,same,?_,?_⟩,ret.frame.2,ret.abi,budgetOK a o release bound⟩,route,release,rfl⟩
  · unfold outputWord
    rw [Nat.add_zero]
    exact code
  · unfold wordAt at offset
    rw [e.geometry.answerWords.2.2.1] at offset
    exact offset

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) plan deterministic
  · intro l a h
    exact ⟨h.1.geometry,(h.2.1.create _ (CallFrame.start a.call).platform a.call.input.peer).heap⟩
  · intro l a h
    exact total h.1 h.2.1 h.2.2.1 h.2.2.2 a.owned
  · intro l a es l' d fs e f x y pub
    obtain ⟨xs,left,rfl⟩ := x
    obtain ⟨ys,right,rfl⟩ := y
    exact history_public e.1 f.1 left right pub

theorem linux_equal : LinuxExpected := verified

end Quic.OnResetStream.RISCV64
