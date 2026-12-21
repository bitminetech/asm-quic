import Expected.QuicConnTellData
import Proofs.QuicConnTellReadWord

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid subinside wordAt)
open Quic.StreamTell.Registered (read64At)

variable {p : Profile} {b : Buffers} {d n : Nat}
    {m t : Bytes} {slots : List (Nat × Address)}

theorem Geometry.connInside (g : Geometry p b) : inside b.state b.connection 2520 :=
  inside_offset g.state (Nat.le_trans g.conn g.tableBound) (by decide)

theorem Geometry.connectionAligned (g : Geometry p b) : b.connection.toNat % 8 = 0 := by
  rw [g.connection_nat,Nat.add_mod,g.aligned _ (by simp),g.connAlign]

theorem Installed.state (h : Installed p b m t slots) (g : Geometry p b)
    (v : Address) (hit : b.state.Contains v) : t v.toNat = m v.toNat :=
  h.outside v (fun w => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v hit
    (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b) w))

theorem Geometry.connRead (g : Geometry p b) (fit : d+n ≤ 2520) (pos : 0 < n) :
    inside b.state (b.connection + BitVec.ofNat 64 d) n :=
  subinside g.connInside (inside_offset (subvalid g.state g.connInside) fit pos)

theorem Geometry.connAligned (g : Geometry p b) (fit : d+8 ≤ 2520) (aligned : d%8 = 0) :
    (b.connection + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have ad : (b.connection + BitVec.ofNat 64 d).toNat = b.connection.toNat+d :=
    offset_nat (subvalid g.state g.connInside) fit (by decide)
  rw [ad,Nat.add_mod,g.connectionAligned,aligned]

theorem Installed.connField (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : d+8 ≤ 2520) :
    wordAt t (b.connection + BitVec.ofNat 64 d) = read64At (localBytes b m) (b.layout.conn+d) := by
  rw [sameWord g.state (g.connRead fit (by decide)) (bank.state g)]
  have ad : (b.connection + BitVec.ofNat 64 d).toNat = b.connection.toNat+d :=
    offset_nat (subvalid g.state g.connInside) fit (by decide)
  simp only [wordAt,ad,g.connection_nat,read64At,HeapAlloc.readLE,localBytes,Nat.add_assoc]

end Quic.ConnTell.Registered
