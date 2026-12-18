import Proofs.QuicOnStopSendingRISCV64Decision


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def history (a : Invocation) (log : List Observation) :=
  (pushLog a.b ++ issueLog a.b).map Observation.step ++ [.peer (peerLog a)] ++
    ((branch a).map Observation.step ++ log) ++ (exitLog a.b).map Observation.step

def plan (x : Entry) (events : List Observation) :=
  ∃ log, Release x.call x.owned log ∧ events = history x.call log

theorem history_public {d : Invocation} {o : Owned a.input} {j : Owned d.input}
    {xs ys} (x : Release a o xs) (y : Release d j ys) (pub : Public .linuxRV o j) :
    history a xs = history d ys := by
  have peer : peerLog a = peerLog d :=
    Quic.PeerStream.RISCV64.history_public (a := template a) (d := template d) pub.directory
  have off : (resolved a.input).offset = (resolved d.input).offset := pub.directory.offset
  unfold Release at x y
  unfold history branch
  rw [← off] at y
  rw [peer,← off]
  by_cases z : (resolved a.input).offset = 0
  · rw [if_pos z] at x y
    rw [if_pos z,if_pos z,x,y,pub.buffers]
  rw [if_neg z] at x y
  rw [if_neg z,if_neg z]
  have mask : already a.input = already d.input := pub.reset z
  have ptr : pointer a.input = pointer d.input := by
    unfold pointer selected
    rw [off,pub.buffers]
  unfold resetPath location
  rw [← mask] at y ⊢
  by_cases bit : already a.input = true
  · rw [if_pos bit] at x y
    rw [if_pos bit,if_pos bit,x,y,ptr,pub.buffers]
  rw [if_neg bit] at x y
  obtain ⟨es,rfl,left,_⟩ := x
  obtain ⟨fs,rfl,right,_⟩ := y
  have active : process (resolved a.input) := ⟨z,show already a.input = false by simpa using bit⟩
  have tell : told a.input = told d.input := pub.notification active
  rw [if_neg bit,if_neg bit,ptr,tell,pub.buffers,left.unique right (pub.queues active)]

theorem budgetOK (a : Invocation) (o : Owned a.input) {log : List Observation} (x : Release a o log)
    (bound : PeerStream.Registered.cost (peerLog a) ≤
      PeerStream.Registered.loopBudget a.input.peer.layout 0 + 9*a.input.peer.layout.count + 192) :
    cost (history a log) ≤ budget machine ⟨a,o⟩ := by
  have len : (branch a).length ≤ 32 := by
    simp only [branch,resetPath,setLog,markLog]
    split <;> repeat' split
    all_goals simp [checkLog,guardLog,put56Log,put64Log,resetLog,extraLog,put48Log,dropLog]
  have costLog : cost log ≤ 96 + 2424 * (o.tx.length + o.rx.length) := by
    unfold Release at x
    split at x
    · simp [x,cost]
    split at x
    · simp [x,cost]
    obtain ⟨es,rfl,_,fit⟩ := x
    exact fit
  change cost _ ≤ PeerStream.Registered.loopBudget a.input.peer.layout 0 +
    9*a.input.peer.layout.count + 352 + 2424 * (o.tx.length + o.rx.length)
  simp only [history,cost_append,cost_steps,cost_one,Observation.cost,List.length_append,
    pushLog,issueLog,exitLog,List.length_cons,List.length_nil]
  omega

theorem total (e : Loaded load a) (lease : Lease a) (drop : DropLease a) (o : Owned a.input) :
    ∃ t es, Completed machine ⟨a,o⟩ t es ∧ plan ⟨a,o⟩ es := by
  obtain ⟨u,save,pushed⟩ := push_all e
  obtain ⟨v,call,look⟩ := issue e pushed
  obtain ⟨w,m,peer,bound,done,h⟩ := child e lease look
  obtain ⟨z,route,x,release,answer⟩ := decision e drop o (resumed e look done) h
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
    exact total h.1 h.2.1 h.2.2 a.owned
  · intro l a es l' d fs _ _ x y pub
    obtain ⟨xs,left,rfl⟩ := x
    obtain ⟨ys,right,rfl⟩ := y
    exact history_public left right pub

theorem linux_equal : LinuxExpected := verified

end Quic.OnStopSending.RISCV64
