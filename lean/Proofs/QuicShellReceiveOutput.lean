import Proofs.QuicShellReceiveRegions

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.Put24.Contract (Load Profile)
open Quic.ShellSockaddr (Family nativeLength)
open Quic.ShellAddress (EntryBuffers expectedByte ipSize ipOffset)
open Quic.ShellAddress.Registered (Placement Public continuation)
open Quic.ShellReceive (Datagram)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

variable {p : Key} {a : Profile} {off n : Nat}

theorem adapterRange (g : Geometry .receive a p) :
    p.localCode .receive a (plus p.entry (adapterRet a)) := by
  have fit : adapterRet a + 1 ≤ (p.body .receive a).size := by
    change adapterRet a + 1 ≤ (image .receive a).code.length
    cases a <;> decide
  have hit := offset_in g.code (inside_offset g.code fit (by decide)) (show 0 < 1 by decide)
  exact .inl (by simpa [plus,Key.body] using hit)

theorem bindReturn {l : Load a} (h : Binding l p) :
    continuation l = plus p.entry (adapterRet a) := by
  have width : adapterSite a + a.callLength = adapterRet a := by cases a <;> decide
  rw [continuation,h.actual,plus_add,width]

theorem placement (g : Geometry .receive a p) (ch : Child a p n)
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

theorem outputRoom (g : Geometry .receive a p) (room : off+2112 ≤ p.extent) :
    inside p.part (buffers a p off).output 32 := by
  change inside p.part (plus p.list off + BitVec.ofNat 64 24) 32
  rw [plus_add]
  exact inside_offset g.part (d := off+24) (w := 32) (by change _ ≤ p.extent;omega) (by decide)

theorem outputNat (g : Geometry .receive a p) (room : off+2112 ≤ p.extent) :
    (buffers a p off).output.toNat = p.list.toNat + off + 24 := by
  change (plus p.list off + BitVec.ofNat 64 24).toNat = _
  rw [plus_add,cursorNat g (by omega),Nat.add_assoc]

theorem shortSource (f : Family) : nativeLength f ≤ 32 := by cases f <;> decide

theorem regions (g : Geometry .receive a p) (ch : Child a p n)
    (al : (p.frame .receive a).toNat % 8 = 0) (room : off+2112 ≤ p.extent)
    (offAl : off%8 = 0) (f : Family) :
    EntryBuffers f (buffers a p off) ((image .receive a).adapter+p.slide) n := by
  have inp := sourceRoom g off
  have out := outputRoom g room
  have small := shortSource f
  have fit : inside (p.stack .receive a) (buffers a p off).input (nativeLength f) :=
    ⟨inp.1,Nat.le_trans (Nat.add_le_add_left small _) inp.2⟩
  refine ⟨⟨?_,Nat.le_trans fit.2 g.stackValid⟩,⟨?_,Nat.le_trans out.2 g.part⟩,?_,?_⟩
  · rw [sourceNat g];have : addrOffset a % 8 = 0 := by cases a <;> decide
    omega
  · rw [outputNat g room];have := g.listAlign;omega
  · intro x hx hy
    exact (g.listApart x (withinRegion g.part out hx)).1 (.inl (withinRegion g.stackValid fit hy))
  · intro x hx hy
    exact (ch.apart x (withinSelf ch.code hy)).1 (.inr ⟨rfl,withinRegion g.part out hx⟩)

theorem peerByte {d : Datagram} {read : Address → BitVec 8}
    (source : ∀ j, 2 ≤ j → j < nativeLength d.family →
      read (plus (buffers a p off).input j) = d.source j) (i : Nat) :
    expectedByte d.family (buffers a p off) read i = d.peer i := by
  have lo : 4 ≤ nativeLength d.family := by cases d.family <;> decide
  have sz : ipOffset d.family + ipSize d.family ≤ nativeLength d.family := by
    cases d.family <;> decide
  have ge : 2 ≤ ipOffset d.family := by cases d.family <;> decide
  have h2 := source 2 (by decide) (by omega)
  have h3 := source 3 (by decide) (by omega)
  unfold Datagram.peer expectedByte
  split
  · rfl
  split
  · simp [plus] at h2 h3
    simp [h2,h3]
  split
  · have small := shortSource d.family
    have val := source (ipOffset d.family + (i-16)) (by omega) (by omega)
    unfold plus at val
    simp [val]
    congr 1
    omega
  · rfl

theorem rounded (d : Datagram) :
    (BitVec.ofNat 64 d.payload.length + 71) &&& (-8#64) = BitVec.ofNat 64 d.size := by
  let x := BitVec.ofNat 64 d.payload.length + 71
  have disj : (x &&& 7#64) &&& (x &&& ~~~7#64) = 0 := by
    rw [BitVec.and_comm x (~~~7#64),← BitVec.and_assoc,BitVec.and_assoc x,
      BitVec.and_not_self];simp
  have eq : (x &&& 7#64) + (x &&& ~~~7#64) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ disj,← BitVec.and_or_distrib_left,
      BitVec.or_not_self,BitVec.and_allOnes]
  have low : (x &&& 7#64).toNat = x.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have count := d.fits
  have val : x.toNat = d.payload.length + 71 := by
    simp [x,BitVec.toNat_add];omega
  change x &&& ~~~7#64 = _
  have rhs : (x &&& 7#64) + BitVec.ofNat 64 d.size = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,low,BitVec.toNat_ofNat,val]
    unfold Datagram.size
    omega
  have both := congrArg (fun y => -(x &&& 7#64) + y) (eq.trans rhs.symm)
  simpa [← BitVec.add_assoc] using both

end Quic.ShellUDP.Receive
