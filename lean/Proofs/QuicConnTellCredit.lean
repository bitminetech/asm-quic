import Proofs.QuicConnTellReleases
import Proofs.QuicStreamTellAfterFacts

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.StreamTell (State Segment takeData)
open Quic.StreamTell.Registered (read64At Matches put consume dropHead keepSuffix afterCredit
  willRelease beforeRelease finishArena)
open Quic.StreamDropRx (view_read read_write_eq write_other)

set_option maxHeartbeats 600000
set_option maxRecDepth 30000

variable {m t u : Bytes} {n start : Nat} {l : StreamFree.Layout}
    {h : Heap m n} {k : Heap t n} {keep edit : Nat → Prop}
    {s : State} {q : StreamTell.Request} {rs : List Nat}

structure CreditView (l : StreamFree.Layout) (m : Bytes) (s : State) : Prop where
  consumed : read64At m (l.conn+2144) = s.credit.connection.consumed
  max : read64At m (l.conn+2128) = s.credit.connection.advertised
  flags : read64At m (l.conn+72) = s.credit.connection.flags
  done : read64At m (l.conn+2176) = BitVec.ofNat 64 s.peerDone
  limit : read64At m (l.conn+2168) = BitVec.ofNat 64 s.peerMax

theorem CreditView.transfer (v : CreditView l m s)
    (same : ∀ d, d+8 ≤ 2184 → readLE t (l.conn+d) 8 = readLE m (l.conn+d) 8) :
    CreditView l t s := by
  exact ⟨(congrArg (BitVec.ofNat 64) (same 2144 (by decide))).trans v.consumed,
    (congrArg (BitVec.ofNat 64) (same 2128 (by decide))).trans v.max,
    (congrArg (BitVec.ofNat 64) (same 72 (by decide))).trans v.flags,
    (congrArg (BitVec.ofNat 64) (same 2176 (by decide))).trans v.done,
    (congrArg (BitVec.ofNat 64) (same 2168 (by decide))).trans v.limit⟩

theorem CreditView.view (v : CreditView l m s) (bound : l.conn+2184 ≤ n)
    (eq : Matches n t m) : CreditView l t s :=
  v.transfer fun _ _ => view_read eq (by omega)

theorem CreditView.transit (v : CreditView l m s) (w : Window l h.start)
    (e : Transit h k edit keep rs)
    (safe : ∀ i, l.conn ≤ i → i < l.conn+2184 → ¬ edit i) :
    CreditView l t s := by
  have := w.low
  have := w.middle
  have := w.table
  have := w.high
  exact v.transfer fun d fit => e.field _ _ (.inr ⟨by omega,by omega⟩)
    fun i lo hi => safe i (by omega) (by omega)

theorem CreditView.retired (v : CreditView l m s) (w : Window l h.start)
    (e : Transit h k (RetireEdit l) keep rs) : CreditView l t s := by
  apply v.transit w e
  have := w.middle
  have := w.table
  intro i lo hi
  rintro (hit|⟨d,rfl|⟨j,_,rfl⟩,a,b⟩)
  · omega
  · unfold StreamFree.Layout.root at a;omega
  · unfold StreamFree.Layout.next StreamFree.Layout.slot StreamAt.slotOffset at a
    omega

theorem readPut (m : Bytes) (d : Nat) (v : BitVec 64) : read64At (put m d v) d = v := by
  have eq : readLE (put m d v) d 8 = v.toNat % 256^8 := read_write_eq m ⟨d,8,v.toNat⟩
  rw [read64At,eq,Nat.mod_eq_of_lt (show v.toNat < 256^8 from v.isLt)]
  simp

theorem readPast (m : Bytes) (d f : Nat) (v : BitVec 64)
    (away : d+8 ≤ f ∨ f+8 ≤ d) : read64At (put m d v) f = read64At m f :=
  congrArg (BitVec.ofNat 64) (write_other m ⟨d,8,v.toNat⟩ f 8 away)

theorem CreditView.consume (v : CreditView l m s) (w : Window l start) (x : Segment) (k : Nat) :
    CreditView l (consume l m s k) (takeData s x k) := by
  have := w.middle
  have := w.table
  constructor <;> simp (disch := omega) only [Quic.StreamTell.Registered.consume,readPut,readPast,takeData,
    StreamTell.append,v.max,v.flags,v.done,v.limit]

theorem CreditView.touchStream (v : CreditView l m s) (w : Window l start)
    (d : Nat) (value : BitVec 64) : CreditView l (put m (l.stream+d) value) s := by
  have := w.middle
  have := w.table
  exact v.transfer fun _ _ => write_other _ _ _ _ (.inr (by dsimp;omega))

theorem consumedCredit (q : StreamTell.Request) (s : State) :
    (afterCredit q s).credit.connection.consumed = s.credit.connection.consumed := by
  simp only [afterCredit,StreamCredit.reference,StreamCredit.replenish]
  split <;> rfl

theorem CreditView.finished (v : CreditView l m s) (w : Window l start) (q : StreamTell.Request) :
    CreditView l (finishArena l q s m) (beforeRelease q s) := by
  have := w.middle
  have := w.table
  have consumed := (consumedCredit q s).symm
  simp only [finishArena,beforeRelease]
  split
  · simp only [StreamTell.replenish]
    split <;> constructor <;>
      simp (disch := omega) only [readPut,readPast,v.consumed,v.limit,consumed] <;> rfl
  · constructor <;> simp (disch := omega) only [readPut,readPast,v.consumed,v.done,v.limit,consumed]
    <;> rfl

end Quic.ConnTell.Registered
