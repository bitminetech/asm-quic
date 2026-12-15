import Proofs.QuicStreamAckedRetry

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {m u : Bytes} {s : Nat} {xs : List Interval} {r : Interval}

variable {q : Request} {v : Option Interval} {n : Nat}
variable {h : Heap m n} {tx retired : List Nat}

theorem incoming_valid (ok : Permitted m q) : q.incoming.start ≤ q.incoming.stop := by
  have h := ok.1
  change q.start.toNat ≤ (q.start + q.length).toNat
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt h]
  omega

theorem staging (ok : Permitted m q)
    (eq : prepare (mark m q) q.stream q.incoming = (u,v)) :
    Prepared q.stream m u v (acknowledged m q) := by
  have cap := ok.2.2.1.2.1
  rw [size_pending] at cap
  obtain ⟨writes,f,p⟩ := mark_facts q m cap
  have valid := stage f p ok.2.2.1 (incoming_valid ok)
  rw [eq] at valid
  exact ⟨writes.trans valid.writes,valid.cap,valid.ordered,valid.logical,valid.retry,valid.retryRange⟩

theorem finish_result {t : Bytes} (ok : Permitted m q) (live : reset m q.stream = false)
    (a : Queue h q.stream tx) (eq : prepare (mark m q) q.stream q.incoming = (u,v))
    (run : StreamAdvance.Result n q.stream u tx retired t) :
    StreamAcked.Result n q m tx retired (retry t q.stream v) := by
  have final := (staging ok eq).final a run
  unfold StreamAcked.Result
  rw [live,if_neg (by decide),eq]
  exact ⟨t,run,rfl,final⟩

theorem result_exists (ok : Permitted m q) (a : Queue h q.stream tx) :
    ∃ retired out, retired <+: tx ∧ StreamAcked.Result n q m tx retired out := by
  cases hl : reset m q.stream with
  | true => exact ⟨[],m,by simp,by simp [StreamAcked.Result,hl]⟩
  | false =>
    obtain ⟨u,v,eq⟩ : ∃ u v, prepare (mark m q) q.stream q.incoming = (u,v) :=
      ⟨_,_,rfl⟩
    have prepared := staging ok eq
    obtain ⟨_,ready,_⟩ := drain_queue _ (prepared.writes.queue a) rfl prepared.cap
    obtain ⟨retired,t,heap,path⟩ := path_total ready
    have outcome : StreamAdvance.Result n q.stream u tx retired (finish q.stream t) :=
      ⟨t,path.result.1,rfl⟩
    exact ⟨retired,_,path.result.2.2.1,finish_result ok hl a eq outcome⟩

end Quic.StreamAcked
