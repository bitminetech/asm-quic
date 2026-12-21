import Proofs.QuicOnAckInstalled


namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subvalid wordAt)

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {v : Address} {r : Region} {d : Nat}

theorem sameWord (valid : r.Valid) (hit : inside r v 8)
    (same : ∀ x, r.Contains x → t x.toNat = m x.toNat) : wordAt t v = wordAt m v := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have eq := same _ (offset_in valid hit hi)
  rw [offset_nat (r := ⟨v,8⟩) (subvalid valid hit) (d := i) (w := 1) (by exact hi) (by decide)] at eq
  exact eq

structure Request where
  space : Address
  count : Address
  delay : Address
  deriving DecidableEq, Repr

structure Arguments (b : Buffers) (m : Bytes) (q : Request) : Prop where
  conn : wordAt m b.request = BitVec.ofNat 64 b.conn
  space : wordAt m (b.request+8) = q.space
  count : wordAt m (b.request+16) = q.count
  delay : wordAt m (b.request+24) = q.delay

theorem Geometry.requestRead (g : Geometry p b) {n : Nat} (fit : d + n ≤ 32) (pos : 0 < n) :
    reads p b (b.request + BitVec.ofNat 64 d) n :=
  .inr (.inl (inside_offset g.args fit pos))

theorem Geometry.requestFit (g : Geometry p b) (fit : d + 8 ≤ 32) :
    (b.request + BitVec.ofNat 64 d).toNat + 8 ≤ 2^64 :=
  subvalid g.args (inside_offset g.args fit (by decide))

theorem Geometry.requestAlign (g : Geometry p b) (fit : d + 8 ≤ 32) (al : d % 8 = 0) :
    (b.request + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  change (b.args.base + BitVec.ofNat 64 d).toNat % 8 = 0
  rw [offset_nat g.args (d := d) (w := 8) fit (by decide)]
  change (b.request.toNat + d) % 8 = 0
  have z := g.aligned b.request (by simp)
  omega

theorem Installed.arguments (bank : Installed p b m t slots) (g : Geometry p b)
    {q : Request} (input : Arguments b m q) : Arguments b t q := by
  have atArg (i : Nat) (ok : i+8 ≤ 32) :
      wordAt t (b.request+BitVec.ofNat 64 i) = wordAt m (b.request+BitVec.ofNat 64 i) :=
    sameWord g.args (inside_offset g.args ok (by decide)) (fun _ => bank.input g (by simp))
  have zero : wordAt t b.request = wordAt m b.request := by simpa using atArg 0 (by decide)
  exact ⟨zero.trans input.conn,(atArg 8 (by decide)).trans input.space,
    (atArg 16 (by decide)).trans input.count,(atArg 24 (by decide)).trans input.delay⟩

end Quic.OnAck.Registered
