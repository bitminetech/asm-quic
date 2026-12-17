import Proofs.QuicShellReceiveJournal
import Expected.QuicShellReceiveNative

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.Put24.Contract (Load Profile)
open Quic.ShellSockaddr (EntryBuffers Within Span Apart)


set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

variable {p : Key} {a : Profile} {off n : Nat}

theorem withinRegion {v x : Address} {r : Region} (valid : r.Valid)
    (fit : inside r v n) (hit : Within v n x) : r.Contains x := by
  obtain ⟨i,lt,rfl⟩ := hit
  exact offset_in valid fit lt

theorem withinSelf {v x : Address} (valid : v.toNat+n ≤ 2^64)
    (hit : Within v n x) : (Region.mk v n).Contains x :=
  withinRegion valid (show inside ⟨v,n⟩ v n from ⟨Nat.le_refl _,Nat.le_refl _⟩) hit

theorem subroom {v : Address} {r : Region} (fit : inside r v n)
    (strict : v.toNat+n < 2^64) (d w : Nat) (small : d+w ≤ n) :
    inside r (plus v d) w := by
  have addr : (plus v d).toNat = v.toNat+d := by
    unfold plus
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show d < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold inside at *
  rw [addr]
  omega

theorem frameOffset (g : Geometry .receive a p) {d : Nat} (fit : d < frameSize .receive a) :
    (plus (p.frame .receive a) d).toNat = (p.frame .receive a).toNat + d := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame .receive a) (frameSize .receive a)).Valid := by
    change (p.frame .receive a).toNat + frameSize .receive a ≤ 2^64
    omega
  exact offset_nat valid (d := d) (w := 1) fit (by decide)

theorem addrFits (a : Profile) : addrOffset a + 32 ≤ frameSize .receive a := by cases a <;> decide
theorem lenFits (a : Profile) : lenOffset a + 4 ≤ frameSize .receive a := by cases a <;> decide

theorem sourceRoom (g : Geometry .receive a p) (off : Nat) :
    inside (p.stack .receive a) (buffers a p off).input 32 :=
  g.room _ _ (addrFits a) (by decide)

theorem lengthRoom (g : Geometry .receive a p) :
    inside (p.stack .receive a) (lenPtr a p) 4 :=
  g.room _ _ (lenFits a) (by decide)

theorem dataRoom (g : Geometry .receive a p) (fit : off+2112 ≤ p.extent) :
    inside p.part (plus p.list off+64) 2048 := by
  change inside p.part (plus p.list off+BitVec.ofNat 64 64) 2048
  rw [plus_add]
  exact inside_offset g.part (d := off+64) (w := 2048) (by change _ ≤ p.extent;omega) (by decide)

theorem dataNat (g : Geometry .receive a p) (fit : off+2112 ≤ p.extent) :
    (plus p.list off+64).toNat = p.list.toNat + off + 64 := by
  change (plus p.list off+BitVec.ofNat 64 64).toNat = _
  rw [plus_add,cursorNat g (by omega),Nat.add_assoc]

theorem sourceNat (g : Geometry .receive a p) (off : Nat) :
    (buffers a p off).input.toNat = (p.frame .receive a).toNat + addrOffset a :=
  frameOffset g (by have := addrFits a;omega)

theorem lenNat (g : Geometry .receive a p) :
    (lenPtr a p).toNat = (p.frame .receive a).toNat + lenOffset a :=
  frameOffset g (by have := lenFits a;omega)

end Quic.ShellUDP.Receive
