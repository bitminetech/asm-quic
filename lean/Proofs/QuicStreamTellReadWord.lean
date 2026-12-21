import Proofs.QuicStreamTellInstalled
import Expected.QuicStreamTellData

namespace Quic.StreamTell.Registered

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

theorem Geometry.requestRead (g : Geometry p b) (fit : d + 8 ≤ 24) :
    inside b.args (b.request + BitVec.ofNat 64 d) 8 :=
  inside_offset g.args fit (by decide)

theorem Geometry.requestAligned (g : Geometry p b) (fit : d + 8 ≤ 24) (aligned : d%8 = 0) :
    (b.request + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have ad : (b.request + BitVec.ofNat 64 d).toNat = b.request.toNat+d :=
    offset_nat g.args fit (by decide)
  rw [ad,Nat.add_mod,g.aligned _ (by simp),aligned]

theorem Installed.argument (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : d + 8 ≤ 24) :
    wordAt t (b.request + BitVec.ofNat 64 d) = wordAt m (b.request + BitVec.ofNat 64 d) :=
  sameWord g.args (g.requestRead fit) (fun _ => bank.input g (by simp))

theorem Installed.req (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : d + 8 ≤ 24) :
    wordAt t (b.request + BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (HeapAlloc.readLE m (b.request.toNat + d) 8) := by
  rw [bank.argument g fit]
  have addr : (b.request + BitVec.ofNat 64 d).toNat = b.request.toNat + d :=
    offset_nat g.args fit (by decide)
  rw [wordAt,addr]

variable {queue : List Segment} {tx : List Nat}

theorem Installed.conn (bank : Installed p b m t slots) (g : Geometry p b)
    (fields : Inputs b m queue tx) :
    wordAt t b.request = BitVec.ofNat 64 b.layout.conn := by
  simpa [fields.conn] using bank.req g (d := 0) (by decide)

theorem Installed.slot (bank : Installed p b m t slots) (g : Geometry p b)
    (fields : Inputs b m queue tx) :
    wordAt t (b.request+8) = BitVec.ofNat 64 b.layout.stream := by
  have h := bank.req g (d := 8) (by decide)
  rw [fields.slot] at h
  exact h

theorem Installed.reserve (bank : Installed p b m t slots) (g : Geometry p b) :
    wordAt t (b.request+16) = BitVec.ofNat 64 (readRequest b m).reserve := by
  simp only [readRequest]
  exact bank.req g (d := 16) (by decide)

theorem Geometry.cellWrite {i : Nat} (g : Geometry p b) (fit : i+8 ≤ frame p) :
    writes p b (cell p b i) 8 :=
  .inr (.inr (.inr (g.frameWord fit (by decide))))

end Quic.StreamTell.Registered
