import Expected.QuicFrameStreamMachine
import Proofs.QuicOnStreamFrameIndependence
import Proofs.QuicFrameStreamFields

namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamDropRx (readLE_agree readLE_succ)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {b c : Buffers} {m n x y : Bytes} {r : Resources b m} {q : Resources c n}
  {o : Owned r} {j : Owned q} {h : Header} {p : Profile}

theorem Geometry.packetCap (g : Geometry p b) : 48 + b.capacity < 2^64 := by
  have a := g.source
  have t := g.valid (b.stack p) (by simp)
  have apart := g.separated (b.stack p) (by simp)
  have size : 48 < (b.stack p).size := by change 48 < writable p + p.stack; cases p <;> decide
  change 48 + b.source.size < 2^64
  unfold Region.Valid at a t
  by_cases empty : b.source.size = 0
  · omega
  by_cases le : b.source.base.toNat ≤ (b.stack p).base.toNat
  · have before := apart (b.stack p).base
    unfold Region.Contains at before
    omega
  have after := apart b.source.base
  unfold Region.Contains at after
  omega

def cpuRead (m : Bytes) (v : Address) := (m v.toNat).toBitVec

theorem packetSlice (g : Geometry p b) (r : Resources b m) :
    wire r.q (view m b.packet) = V3.slice (cpuRead m) b.packet r.q.first r.q.stop := by
  have size := r.cap
  have valid : b.packet.toNat + b.capacity ≤ 2^64 := g.source
  have within := r.extent
  have ordered := r.ordered
  unfold wire V3.slice Vget.wireBytes
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show r.q.stop-r.q.first < 2^64 by omega)]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [cpuRead,Vget.relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show r.q.first < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.packet.toNat+r.q.first < 2^64 by omega),
    Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.packet.toNat+(r.q.first+i) < 2^64 by omega),
    UInt8.ofBitVec_toBitVec,view,Nat.add_assoc]

theorem headerBounds (g : Geometry p b) (ok : decoded r = some h) :
    r.q.first < h.cursor ∧ h.cursor ≤ r.q.first+24 ∧ h.next ≤ r.q.stop ∧
    h.base % 8 = 0 ∧ h.base + h.skip = h.cursor ∧ h.skip ≤ 7 ∧
    h.base + (h.skip+h.count) ≤ r.q.stop := by
  rw [decoded,packetSlice g r] at ok
  exact payloadBounds r.q h r.cap r.ordered r.lo r.hi ok

theorem readInjective {u v k : Nat} (same : readLE x u k = readLE y v k) :
    ∀ i < k, x (u+i) = y (v+i) := by
  induction k generalizing u v with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [readLE_succ,readLE_succ] at same
    have a := UInt8.toNat_lt (x u)
    have b := UInt8.toNat_lt (y v)
    rintro (_|i) hi
    · apply UInt8.toNat_inj.mp
      simp only [Nat.add_zero]; omega
    · have eq := ih (u := u+1) (v := v+1) (by omega) i (by omega)
      rwa [show u+1+i = u+i.succ by omega,show v+1+i = v+i.succ by omega] at eq

theorem matchingRequest (s : Staged o h x) (t : Staged j h y) (conn : r.q.conn = q.q.conn) :
    Agree 48 (view x b.inner.request) (view y c.inner.request) := by
  have block (d : Nat) (eq : readLE x (b.inner.request.toNat+d) 8 =
      readLE y (c.inner.request.toNat+d) 8) (i : Nat) (lo : d ≤ i) (hi : i < d+8) :
      view x b.inner.request i = view y c.inner.request i := by
    have z := readInjective eq (i-d) (by omega)
    simpa only [view,Nat.add_assoc,Nat.add_sub_of_le lo] using z
  intro i hi
  by_cases h0 : i < 8
  · exact block 0 (by simpa only [Nat.add_zero,s.owner,t.owner] using conn) i (by omega) h0
  by_cases h1 : i < 16
  · exact block 8 (s.query.trans t.query.symm) i (by omega) h1
  by_cases h2 : i < 24
  · exact block 16 (s.offset.trans t.offset.symm) i (by omega) h2
  by_cases h3 : i < 32
  · exact block 24 (s.count.trans t.count.symm) i (by omega) h3
  by_cases h4 : i < 40
  · exact block 32 (s.skip.trans t.skip.symm) i (by omega) h4
  exact block 40 (s.final.trans t.final.symm) i (by omega) hi

end Quic.FrameStream.Registered
