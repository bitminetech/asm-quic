import Proofs.QuicExpandLabelRISCV64Copy
import Proofs.QuicExpandLabelRISCV64Save
import Proofs.QuicExpandLabelEncoding

noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}


theorem inbound (e : Entry p base s perm) (r : Span (bottom s) 1520 src len)
    (read : ∀ a n, rangeAt src len a n → readAt p s a n) (b : len ≤ 64)
    (lo : 104 ≤ off) (hi : off+len ≤ 576) : ReadSpan p s src off len := by
  have st := floor e
  refine ⟨b,read,?_,?_,?_,?_,?_⟩
  · intro k n fit width al
    exact stackWrite (by omega) width al
  · intro i hi' j hj eq
    have outside : ¬ within (bottom s) 1520 (offset src i) := r.away hi'
    rw [eq] at outside
    exact outside (narrow e (st.absolute (by omega)))
  · intro i hi' j hj k hk eq
    unfold slot cursor at eq
    rw [offsetPlus] at eq
    have := offsetInj (by omega) (by omega) eq
    omega
  · intro j hj k hk eq
    unfold slot cursor at eq
    rw [offsetPlus] at eq
    have := offsetInj (by omega) (by omega) eq
    omega
  · intro i hi' hit
    exact r.away hi' (narrow e (st.sub (i:=576) (j:=16) (by decide) (by decide) _ hit))

def outOff (s : RAMMachine) := ((pointers s).dst - stack s).toNat

theorem outCursor (s : RAMMachine) (i : Nat) :
    cursor (stack s) (outOff s+ i) = offset (pointers s).dst i := by
  rw [cursor,← offsetPlus,outOff]
  simp only [offset,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  bv_omega

theorem outbound (e : Entry p base s perm) :
    ReadSpan p s (offset (stack s) 512) (outOff s) (pointers s).length.toNat := by
  have b := e.buffers.length
  have st := floor e
  have sep (i : Nat) (hi : i < (pointers s).length.toNat) :
      ¬ within (stack s) 592 (cursor (stack s) (outOff s+ i)) := by
    rw [outCursor]
    exact fun hit => e.buffers.output.away hi (narrow e hit)
  refine ⟨b,?_,?_,?_,?_,?_,?_⟩
  · rintro a n ⟨width,i,fit,rfl,al⟩
    left
    rw [offsetPlus] at al ⊢
    exact ⟨width,512+ i,by omega,rfl,al⟩
  · intro k n fit width al
    rw [outCursor] at al ⊢
    exact .inr ⟨width,k,fit,rfl,al⟩
  · intro i hi j hj eq
    apply sep j hj
    rw [← eq,offsetPlus]
    exact st.absolute (by omega)
  · intro i hi j hj k hk eq
    apply sep k hk
    rw [← eq,slot,offsetPlus]
    exact st.absolute (by omega)
  · intro j hj k hk eq
    apply sep k hk
    rw [← eq,slot,offsetPlus]
    exact st.absolute (by omega)
  · intro i hi
    rw [offsetPlus]
    change ¬ within (atByte (stack s) 576) 16 (atByte (stack s) (512+ i))
    rw [within,st.index (by decide),st.index (by omega)]
    omega

def Same (p : Placement) (s t u : RAMMachine) (i n : Nat) :=
  ∀ a, within (offset (stack s) i) n a → (view p u).byteAt a = (view p t).byteAt a

theorem Same.trans (h : Same p s t u i n) (g : Same p s u z i n) : Same p s t z i n :=
  fun _ hit => (g _ hit).trans (h _ hit)

theorem Same.word (h : Same p s t u i n) (e : Entry p base s perm)
    (lo : i ≤ k) (hi : k+8 ≤ i+n) (fit : i+n ≤ 592) :
    rd p u (offset (stack s) k) = rd p t (offset (stack s) k) := by
  apply mapped_agrees
  intro j hj
  apply h
  change within (atByte (stack s) i) n (atByte (atByte (stack s) k) j)
  rw [Quic.HkdfExtract.plus,within,(floor e).index (by omega),(floor e).index (by omega)]
  omega

theorem Same.bytes (h : Same p s t u i n) (e : Entry p base s perm)
    (lo : i ≤ k) (hi : k+j ≤ i+n) (fit : i+n ≤ 592) :
    collect (view p u).byteAt (offset (stack s) k) j =
      collect (view p t).byteAt (offset (stack s) k) j := by
  apply collect_eq
  intro l hl
  apply h
  change within (atByte (stack s) i) n (atByte (atByte (stack s) k) l)
  rw [Quic.HkdfExtract.plus,within,(floor e).index (by omega),(floor e).index (by omega)]
  omega

theorem Copied.same (h : Copied tag p base src s t u pc off len) (e : Entry p base s perm)
    (b : off+len ≤ 576) (hi : i+n ≤ off) : Same p s t u i n := by
  obtain ⟨v,d,f⟩ := h.changed
  intro a hit
  change within (atByte (stack s) i) n a at hit
  rw [within,(floor e).index (by omega)] at hit
  refine (f _ ?_).trans (d a (by rw [within,(floor e).index (by decide)];omega))
  intro j hj eq
  change a = atByte (stack s) (off+j) at eq
  rw [eq,(floor e).index (by omega)] at hit
  omega

theorem Copied.localMem (h : Copied tag p base src s t u pc off len) (e : Entry p base s perm)
    (b : off+len ≤ 576) (f : Local p s t) : Local p s u := by
  obtain ⟨v,d,g⟩ := h.changed
  intro a away
  refine (g _ ?_).trans ((d.outside (floor e) (by decide) (by decide) away).trans (f _ away))
  rintro j hj rfl
  exact away ((floor e).absolute (by omega))

theorem Copied.data (h : Copied tag p base src s t u pc off len) (e : Entry p base s perm)
    (f : Local p s t) (r : Span (bottom s) 1520 src len) :
    collect (view p u).byteAt (offset (stack s) off) len = collect (view p s).byteAt src len := by
  apply collect_eq
  intro j hj
  change (view p u).byteAt (offset (offset (stack s) off) j) = _
  rw [offsetPlus]
  exact (h.bytes j hj).trans (f _ fun hit => r.away hj (narrow e hit))

end Quic.ExpandLabel.RISCV64
