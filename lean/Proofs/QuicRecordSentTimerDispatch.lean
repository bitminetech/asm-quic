import Expected.QuicRecordSentContract

namespace Quic.RecordSent.Registered
open Quic.Baseline (Equal Address)
open Quic.SetLossTimer.RFC9002 (First choose)
open Quic.SetLossTimer.RFC9002.Registered (Target Witness Total steps requirements)

theorem timerDispatch {p} (m : Target p) (checked : Equal (requirements m))
    (c : m.Call) (adm : m.admitted c) (base ret : Address)
    (b : (m.load c).base = base) (r : (m.load c).ret = ret)
    (x : Input) (inputs : m.inputs c = x.timer) :
    ∃ t es, Witness m c t es ∧
      First (m.advance base) (fun u => m.pc u = some ret) (m.start c) t ∧
      m.pc t = some ret ∧ m.abi c t ∧ m.output c t (choose x.timer) ∧ es.length ≤ steps p ∧
      ∀ u, First (m.advance base) (fun v => m.pc v = some ret) (m.start c) u → t = u := by
  have total : Total m := checked.terminationAndBounds
  obtain ⟨t,es,w⟩ := total c adm
  have raw := w.returns
  unfold SetLossTimer.RFC9002.Registered.Returns at raw
  rw [b,r] at raw
  have output := w.output
  simp only [inputs, SetLossTimer.RFC9002.reference] at output
  exact ⟨t,es,w,raw,raw.2,w.abi,output,w.limit,fun _ other =>
    SetLossTimer.RFC9002.First.unique raw other⟩

end Quic.RecordSent.Registered
