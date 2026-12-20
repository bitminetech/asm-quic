import Proofs.QuicStreamOutInstalled
import Expected.QuicStreamOutData

namespace Quic.StreamOut.Registered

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

theorem Geometry.requestRead (g : Geometry p b) (fit : d + 8 ≤ 40) :
    inside b.args (b.request + BitVec.ofNat 64 d) 8 :=
  inside_offset g.args fit (by decide)

theorem Geometry.requestAligned (g : Geometry p b) (fit : d + 8 ≤ 40) (aligned : d%8 = 0) :
    (b.request + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have ad : (b.request + BitVec.ofNat 64 d).toNat = b.request.toNat+d :=
    offset_nat g.args fit (by decide)
  rw [ad,Nat.add_mod,g.aligned _ (by simp),aligned]

theorem Installed.argument (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : d + 8 ≤ 40) :
    wordAt t (b.request + BitVec.ofNat 64 d) = wordAt m (b.request + BitVec.ofNat 64 d) :=
  sameWord g.args (g.requestRead fit) (fun _ => bank.input g (by simp [Buffers.inputs]))

theorem Installed.offset (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.request) = wordAt m (b.request)) :
    wordAt t (b.request) = BitVec.ofNat 64 b.streamOffset := by
  have same : wordAt t (b.request) = wordAt m (b.request) := by
    simpa using bank.argument g (d := 0) (by decide)
  rw [same,← initial,← fields.offset,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Installed.conn (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.request+8) = wordAt m (b.request+8)) :
    wordAt t (b.request+8) = BitVec.ofNat 64 b.connOffset := by
  have same : wordAt t (b.request+8) = wordAt m (b.request+8) :=
    bank.argument g (d := 8) (by decide)
  rw [same,← initial,← fields.conn,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Installed.space (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.request+16) = wordAt m (b.request+16)) :
    wordAt t (b.request+16) = b.gate.spaceFlags.toBitVec := by
  have same : wordAt t (b.request+16) = wordAt m (b.request+16) :=
    bank.argument g (d := 16) (by decide)
  rw [same,← initial,fields.space]

theorem Installed.room (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.request+24) = wordAt m (b.request+24)) :
    wordAt t (b.request+24) = BitVec.ofNat 64 b.q.room := by
  have same : wordAt t (b.request+24) = wordAt m (b.request+24) :=
    bank.argument g (d := 24) (by decide)
  rw [same,← initial,← fields.room,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Installed.skip (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.request+32) = wordAt m (b.request+32)) :
    wordAt t (b.request+32) = BitVec.ofNat 64 b.q.skip := by
  have same : wordAt t (b.request+32) = wordAt m (b.request+32) :=
    bank.argument g (d := 32) (by decide)
  rw [same,← initial,← fields.skip,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.StreamOut.Registered
