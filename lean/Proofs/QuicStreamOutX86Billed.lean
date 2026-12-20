import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86BillChecks

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def billLog (p : Profile) (b : Buffers) (job : Transfer) (n : Nat) :=
  let first := reloadLog p b ++ chargeStreamLog b ++ chargeConnectionLog b ++ shortWriteLog p b
  if n < job.count then first
  else if job.fin then first ++ withoutFinLog p b ++ publishFinLog b
  else first ++ withoutFinLog p b

theorem billLength (p : Profile) (b : Buffers) (job : Transfer) (n : Nat) :
    (billLog p b job n).length ≤ 15 := by
  simp only [billLog]
  split
  · exact Nat.le_of_ble_eq_true rfl
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem billScope (e : Loaded l a) (job : Transfer) (n : Nat) :
    Scoped os.profile a.b (billLog os.profile a.b job n) := by
  have head := (((reloadScope e).append (chargeStreamScope e)).append
    (chargeConnectionScope e)).append (shortWriteScope e)
  simp only [billLog]
  split
  · exact head
  split
  · exact (head.append (withoutFinScope e)).append (publishFinScope e)
  exact head.append (withoutFinScope e)

theorem commitFresh (e : Loaded l a) (prior : Prior a.b.q q)
    (src : Returned a q (freshJob a.b q) .fresh ans s)
    (eq : frameResult a.b (bytes a.initial.mem) q (freshJob a.b q) = ans) (ok : reply ans = .sent) :
    ∃ t, Path engine os.profile a.b (billLog os.profile a.b (freshJob a.b q) ans.report.1) s t ∧
      DataAt a t 1339 (billed (afterFrame a.b q (freshJob a.b q) ans) (freshJob a.b q) ans.report.1) := by
  have count := sentCount prior.toWithin eq ok
  have bound : (freshJob a.b q).count < 2^64 := creditBound e.geometry q
  have small := Nat.lt_of_le_of_lt count bound
  obtain ⟨v,load,loaded⟩ := reload e src ok
  have tx := creditStream e.geometry prior count
  have conn := (loaded.view.words e).creditConnection (i := ans.report.1) count
  obtain ⟨w,p1,h1⟩ := chargeStream e loaded tx
  obtain ⟨y,p2,h2⟩ := chargeConnection e h1 conn
  obtain ⟨u,p3,h3⟩ := shortWrite e h2 small bound
  have head := ((load.append p1).append p2).append p3
  simp only [billLog,billed]
  by_cases short : ans.report.1 < (freshJob a.b q).count
  · simp only [if_pos short] at h3 ⊢
    exact ⟨_,head,h3.view⟩
  simp only [if_neg short] at h3 ⊢
  obtain ⟨z,p4,h4⟩ := withoutFin e h3
  cases fin : (freshJob a.b q).fin with
  | false =>
    simp only [fin,if_true,Bool.false_eq_true,if_false] at h4 ⊢
    exact ⟨_,head.append p4,h4.view⟩
  | true =>
    simp only [fin,if_true,Bool.true_eq_false,if_false] at h4 ⊢
    obtain ⟨t,p5,h5⟩ := publishFin e h4.view
    exact ⟨_,(head.append p4).append p5,h5⟩

end Quic.StreamOut.X86_64
