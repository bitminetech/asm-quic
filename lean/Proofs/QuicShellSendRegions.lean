import Proofs.QuicShellSendCursor
import Expected.QuicShellSendNative

namespace Quic.ShellUDP.Send
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.Put24.Contract (Load Profile)
open Quic.ShellSockaddr (EntryBuffers Within Span Apart)
open Quic.ShellSockaddr.Registered (Placement Public linkedEntry linkedCalls continuation)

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

theorem adapterRange (g : Geometry .send a p) :
    p.localCode .send a (plus p.entry (adapterRet a)) := by
  have fit : adapterRet a + 1 ≤ (p.body .send a).size := by
    change adapterRet a + 1 ≤ (image .send a).code.length
    cases a <;> decide
  have hit := offset_in g.code (inside_offset g.code fit (by decide)) (show 0 < 1 by decide)
  exact .inl (by simpa [plus,Key.body] using hit)

theorem bindReturn {l : Load a} (h : Binding l p) :
    continuation l = plus p.entry (adapterRet a) := by
  have width : adapterSite a + a.callLength = adapterRet a := by cases a <;> decide
  rw [continuation,h.actual,plus_add,width]

theorem placement (g : Geometry .send a p) (ch : Child a p n)
    {l : Load a} (h : Binding l p) (k : Public)
    (base : k.entry = l.actualEntry) (ret : k.target = plus p.entry (adapterRet a)) :
    Placement l n k := by
  refine ⟨h.entry.trans ?_,?_,base,ret.trans (bindReturn h).symm,?_,?_⟩
  · cases a <;> rfl
  · rw [h.site];cases a <;> decide
  · rw [base,h.target];exact ch.code
  · rw [base,h.target,ret]
    intro hit
    exact (ch.apart _ (withinSelf ch.code hit)).2.1 (adapterRange g)

theorem inputRoom (g : Geometry .send a p) (room : off+64 ≤ p.extent) :
    inside p.part (buffers a p off).input 32 := by
  change inside p.part (plus p.list off + BitVec.ofNat 64 24) 32
  rw [plus_add]
  exact inside_offset g.part (d := off+24) (w := 32) (by change _ ≤ p.extent;omega) (by decide)

theorem addrFits (a : Profile) : addrOffset a + 32 ≤ frameSize .send a := by cases a <;> decide
theorem lenFits (a : Profile) : lenOffset a + 8 ≤ frameSize .send a := by cases a <;> decide

theorem outputRoom (g : Geometry .send a p) (off : Nat) :
    inside (p.stack .send a) (buffers a p off).output 32 :=
  g.room _ _ (addrFits a) (by decide)

theorem lengthRoom (g : Geometry .send a p) (off : Nat) :
    inside (p.stack .send a) (buffers a p off).length 8 :=
  g.room _ _ (lenFits a) (by decide)

theorem frameOffset (g : Geometry .send a p) {d : Nat} (fit : d < frameSize .send a) :
    (plus (p.frame .send a) d).toNat = (p.frame .send a).toNat + d := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame .send a) (frameSize .send a)).Valid := by
    change (p.frame .send a).toNat + frameSize .send a ≤ 2^64
    omega
  exact offset_nat valid (d := d) (w := 1) fit (by decide)

theorem outputNat (g : Geometry .send a p) (off : Nat) :
    (buffers a p off).output.toNat = (p.frame .send a).toNat + addrOffset a :=
  frameOffset g (by have := addrFits a;omega)

theorem lengthNat (g : Geometry .send a p) (off : Nat) :
    (buffers a p off).length.toNat = (p.frame .send a).toNat + lenOffset a :=
  frameOffset g (by have := lenFits a;omega)

theorem inputNat (g : Geometry .send a p) (room : off+64 ≤ p.extent) :
    (buffers a p off).input.toNat = p.list.toNat + off + 24 := by
  change (plus p.list off + BitVec.ofNat 64 24).toNat = _
  rw [plus_add,cursorNat g (by omega),Nat.add_assoc]

theorem regions (g : Geometry .send a p) (ch : Child a p n)
    (al : (p.frame .send a).toNat % 8 = 0) (room : off+64 ≤ p.extent) (offAl : off%8 = 0) :
    EntryBuffers (buffers a p off) ((image .send a).adapter+p.slide) n := by
  have inp := inputRoom g room
  have out := outputRoom g off
  have len := lengthRoom g off
  have outFit := Nat.le_trans out.2 g.stackValid
  have lenFit := Nat.le_trans len.2 g.stackValid
  refine ⟨⟨?_,Nat.le_trans inp.2 g.part⟩,⟨?_,outFit⟩,⟨?_,lenFit⟩,?_,?_,?_,?_,?_⟩
  · rw [inputNat g room];have := g.listAlign;omega
  · rw [outputNat g];have : addrOffset a % 8 = 0 := by cases a <;> decide
    omega
  · rw [lengthNat g];have : lenOffset a % 8 = 0 := by cases a <;> decide
    omega
  · intro x hx hy
    exact (g.listApart x (withinRegion g.part inp hy)).1 (.inl (withinRegion g.stackValid out hx))
  · intro x hx hy
    exact (g.listApart x (withinRegion g.part inp hy)).1 (.inl (withinRegion g.stackValid len hx))
  · intro x hx hy
    have left := withinSelf outFit hx
    have right := withinSelf lenFit hy
    change (buffers a p off).output.toNat ≤ x.toNat ∧ x.toNat < (buffers a p off).output.toNat + 32 at left
    change (buffers a p off).length.toNat ≤ x.toNat ∧ x.toNat < (buffers a p off).length.toNat + 8 at right
    rw [outputNat g] at left
    rw [lengthNat g] at right
    have sep : addrOffset a + 32 ≤ lenOffset a ∨ lenOffset a + 8 ≤ addrOffset a := by cases a <;> decide
    omega
  · intro x hx hy
    exact (ch.apart x (withinSelf ch.code hy)).1 (.inl (withinRegion g.stackValid out hx))
  · intro x hx hy
    exact (ch.apart x (withinSelf ch.code hy)).1 (.inl (withinRegion g.stackValid len hx))

end Quic.ShellUDP.Send
