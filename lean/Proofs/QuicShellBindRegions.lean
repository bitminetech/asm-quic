import Proofs.QuicShellBindGeometry
import Expected.QuicShellBindNative

namespace Quic.ShellUDP.Bind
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

theorem encodeLinked {v : Word} (h : (.encode,v) ∈ (image .bind a).children) :
    v = ShellSockaddr.Registered.linkedEntry a := by
  cases a <;> simp [image] at h <;> exact h

theorem encodeTarget {v : ShellSend.Peer} {l : Load a} (h : Binding l p (.encode v) .encode) :
    l.actualEntry = ShellSockaddr.Registered.linkedEntry a + p.slide := by
  rw [h.target,encodeLinked h.entry]

theorem encodePlacement (g : Geometry .bind a p)
    (ch : ChildText a p .encode (ShellSockaddr.Registered.linkedEntry a) n)
    {v : ShellSend.Peer} {l : Load a} (h : Binding l p (.encode v) .encode) (k : ShellSockaddr.Registered.Public)
    (base : k.entry = l.actualEntry) (ret : k.target = resume a p (.encode v)) :
    ShellSockaddr.Registered.Placement l n k := by
  refine ⟨encodeLinked h.entry,?_,base,ret.trans h.next.symm,?_,?_⟩
  · rw [h.site];cases a <;> simp only [transfer,ordinal,Key.body] <;> decide
  · rw [base,encodeTarget h];exact ch.code
  · rw [base,encodeTarget h,ret]
    intro hit
    apply (ch.apart _ (withinSelf ch.code hit)).2.1
    have fit : (transfer a (.encode v)).resume + 1 ≤ (p.body .bind a).size := by
      cases a <;> simp only [transfer,ordinal,Key.body] <;> decide
    have found := offset_in g.code (inside_offset g.code fit (by decide)) (show 0 < 1 by decide)
    exact .inl (by simpa [plus,Key.body,resume] using found)

theorem decodeLinked {v : Word} (h : (.decode,v) ∈ (image .bind a).children) :
    v = ShellAddress.Registered.linkedEntry a := by
  cases a <;> simp [image] at h <;> exact h

theorem decodeTarget {f : ShellSockaddr.Family} {i : Option Nat} {l : Load a} (h : Binding l p (.decode f i) .decode) :
    l.actualEntry = ShellAddress.Registered.linkedEntry a + p.slide := by
  rw [h.target,decodeLinked h.entry]

theorem decodePlacement (g : Geometry .bind a p)
    (ch : ChildText a p .decode (ShellAddress.Registered.linkedEntry a) n)
    {f : ShellSockaddr.Family} {i : Option Nat} {l : Load a} (h : Binding l p (.decode f i) .decode) (k : ShellAddress.Registered.Public)
    (base : k.entry = l.actualEntry) (ret : k.target = resume a p (.decode f i)) :
    ShellAddress.Registered.Placement l n k := by
  refine ⟨decodeLinked h.entry,?_,base,ret.trans h.next.symm,?_,?_⟩
  · rw [h.site];cases i <;> cases a <;> simp only [transfer,ordinal,Key.body] <;> decide
  · rw [base,decodeTarget h];exact ch.code
  · rw [base,decodeTarget h,ret]
    intro hit
    apply (ch.apart _ (withinSelf ch.code hit)).2.1
    have fit : (transfer a (.decode f i)).resume + 1 ≤ (p.body .bind a).size := by
      cases i <;> cases a <;> simp only [transfer,ordinal,Key.body] <;> decide
    have found := offset_in g.code (inside_offset g.code fit (by decide)) (show 0 < 1 by decide)
    exact .inl (by simpa [plus,Key.body,resume] using found)

theorem addrFits (a : Profile) : addrOffset a + 32 ≤ frameSize .bind a := by cases a <;> decide
theorem lenFits (a : Profile) : lenOffset a + 8 ≤ frameSize .bind a := by cases a <;> decide

theorem outputRoom (g : Geometry .bind a p) :
    inside (p.stack .bind a) (encodeBuffers a p).output 32 :=
  g.room _ _ (addrFits a) (by decide)

theorem lengthRoom (g : Geometry .bind a p) :
    inside (p.stack .bind a) (encodeBuffers a p).length 8 :=
  g.room _ _ (lenFits a) (by decide)

theorem frameOffset (g : Geometry .bind a p) {d : Nat} (fit : d < frameSize .bind a) :
    (plus (p.frame .bind a) d).toNat = (p.frame .bind a).toNat + d := by
  have low := g.low
  have fn := g.frame_nat
  have valid : (Region.mk (p.frame .bind a) (frameSize .bind a)).Valid := by
    change (p.frame .bind a).toNat + frameSize .bind a ≤ 2^64
    omega
  exact offset_nat valid (d := d) (w := 1) fit (by decide)

theorem outputNat (g : Geometry .bind a p) :
    (encodeBuffers a p).output.toNat = (p.frame .bind a).toNat + addrOffset a :=
  frameOffset g (by have := addrFits a;omega)

theorem lengthNat (g : Geometry .bind a p) :
    (encodeBuffers a p).length.toNat = (p.frame .bind a).toNat + lenOffset a :=
  frameOffset g (by have := lenFits a;omega)

theorem encodeRegions (g : Geometry .bind a p)
    (ch : ChildText a p .encode (linkedEntry a) n)
    (al : (p.frame .bind a).toNat % 8 = 0) :
    EntryBuffers (encodeBuffers a p) (linkedEntry a+p.slide) n := by
  have inp : inside p.request (encodeBuffers a p).input 32 := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have out := outputRoom g
  have len := lengthRoom g
  have outFit := Nat.le_trans out.2 g.stackValid
  have lenFit := Nat.le_trans len.2 g.stackValid
  refine ⟨⟨g.requestAlign,Nat.le_trans inp.2 g.request⟩,⟨?_,outFit⟩,⟨?_,lenFit⟩,?_,?_,?_,?_,?_⟩
  · rw [outputNat g];have : addrOffset a % 8 = 0 := by cases a <;> decide
    omega
  · rw [lengthNat g];have : lenOffset a % 8 = 0 := by cases a <;> decide
    omega
  · intro x hx hy
    exact (g.requestApart x (withinRegion g.request inp hy)).1 (.inl (.inl (withinRegion g.stackValid out hx)))
  · intro x hx hy
    exact (g.requestApart x (withinRegion g.request inp hy)).1 (.inl (.inl (withinRegion g.stackValid len hx)))
  · intro x hx hy
    have left := withinSelf outFit hx
    have right := withinSelf lenFit hy
    change (encodeBuffers a p).output.toNat ≤ x.toNat ∧ x.toNat < (encodeBuffers a p).output.toNat + 32 at left
    change (encodeBuffers a p).length.toNat ≤ x.toNat ∧ x.toNat < (encodeBuffers a p).length.toNat + 8 at right
    rw [outputNat g] at left
    rw [lengthNat g] at right
    have sep : addrOffset a + 32 ≤ lenOffset a ∨ lenOffset a + 8 ≤ addrOffset a := by cases a <;> decide
    omega
  · intro x hx hy
    exact (ch.apart x (withinSelf ch.code hy)).1 (.inl (.inl (withinRegion g.stackValid out hx)))
  · intro x hx hy
    exact (ch.apart x (withinSelf ch.code hy)).1 (.inl (.inl (withinRegion g.stackValid len hx)))

def destination (p : Key) : Option Nat → Region
  | none => p.part
  | some _ => p.buffer .bind

def fitsSlot (i : Option Nat) := ∀ k, i = some k → k < 4

theorem destValid (g : Geometry .bind a p) (i : Option Nat) : (destination p i).Valid := by
  cases i
  · exact g.part
  · exact g.buffer

theorem destRoom (g : Geometry .bind a p) {i : Option Nat} (ok : fitsSlot i) :
    inside (destination p i) (decodeBuffers a p i).output 32 ∧
    (decodeBuffers a p i).output.toNat % 8 = 0 := by
  cases i with
  | none =>
    have h := offset_nat g.part (d := 8) (w := 32) (by change _ ≤ 40;decide) (by decide)
    refine ⟨inside_offset g.part (d := 8) (by change _ ≤ 40;decide) (by decide),?_⟩
    change (p.part.base+BitVec.ofNat 64 8).toNat % 8 = 0
    rw [h];change (p.list.toNat+8)%8 = 0;have := g.listAlign;omega
  | some k =>
    have bound := ok k rfl
    have fit : 16+40*k+8+32 ≤ (p.buffer .bind).size := by change _ ≤ 176;omega
    have h := offset_nat g.buffer fit (by decide)
    have add : plus p.arg (16+40*k)+8 = plus p.arg (16+40*k+8) := by
      simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
    change inside (p.buffer .bind) (plus p.arg (16+40*k)+8) 32 ∧ _
    simp only [decodeBuffers,add]
    refine ⟨inside_offset g.buffer fit (by decide),?_⟩
    change (plus (p.buffer .bind).base (16+40*k+8)).toNat % 8 = 0
    unfold plus;rw [h];change (p.arg.toNat+_)%8 = 0;have := g.aligned;omega

theorem destApart (g : Geometry .bind a p) {i : Option Nat} {x : Word}
    (h : (destination p i).Contains x) : ¬ (p.stack .bind a).Contains x ∧ p.changed .bind a x := by
  cases i
  · exact ⟨fun hx => (g.listApart x h).1 (.inl hx),.inr (.inl h)⟩
  · exact ⟨g.apart x h,.inr (.inr h)⟩

theorem decodeRegions (g : Geometry .bind a p)
    (ch : ChildText a p .decode (ShellAddress.Registered.linkedEntry a) n)
    (al : (p.frame .bind a).toNat % 8 = 0) {i : Option Nat} (ok : fitsSlot i)
    (f : ShellSockaddr.Family) :
    ShellAddress.EntryBuffers f (decodeBuffers a p i)
      (ShellAddress.Registered.linkedEntry a+p.slide) n := by
  have inp := outputRoom g
  obtain ⟨out,aligned⟩ := destRoom g ok
  have small : ShellSockaddr.nativeLength f ≤ 32 := by cases f <;> decide
  have fit : inside (p.stack .bind a) (decodeBuffers a p i).input (ShellSockaddr.nativeLength f) :=
    ⟨inp.1,Nat.le_trans (Nat.add_le_add_left small _) inp.2⟩
  have valid := destValid g i
  refine ⟨⟨?_,Nat.le_trans fit.2 g.stackValid⟩,⟨aligned,Nat.le_trans out.2 valid⟩,?_,?_⟩
  · change (encodeBuffers a p).output.toNat % 8 = 0
    rw [outputNat g];have : addrOffset a % 8 = 0 := by cases a <;> decide
    omega
  · intro x hx hy
    exact (destApart g (withinRegion valid out hx)).1 (withinRegion g.stackValid fit hy)
  · intro x hx hy
    exact (ch.apart x (withinSelf ch.code hy)).1 (destApart g (withinRegion valid out hx)).2

end Quic.ShellUDP.Bind
