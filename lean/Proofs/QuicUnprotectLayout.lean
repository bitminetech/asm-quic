import Expected.QuicUnprotectMemory
import Expected.QuicHpCoreOutcome
import Proofs.QuicExpandLabelEncoding

namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader Span)
variable {p : Args} {lo a b : Addr} {n k i j : Nat} {m t u : Reader}

theorem index (room : a.toNat + n ≤ 2^64) (hi : i < n) :
    (atByte a i).toNat = a.toNat + i := by
  rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem subrange (room : a.toNat+n ≤ 2^64) (bound : i+j ≤ n)
    (hit : within (atByte a i) j b) : within a n b := by
  unfold within at *
  rw [index room (show i < n by omega)] at hit
  omega

theorem segment (h : Span lo k a n) (start : i < n) (bound : i+j ≤ n) :
    Span lo k (atByte a i) j := by
  constructor
  · rw [index h.bound start]
    have := h.bound
    omega
  · exact fun x hit => h.apart _ (subrange h.bound bound hit)

theorem Args.windowAt (p : Args) : p.window = atByte p.buf p.pn.toNat := by
  simp [Args.window,atByte]

theorem Args.sourceAt (p : Args) : p.source = atByte p.buf (p.pn.toNat+4) := by
  rw [Args.source,p.windowAt,← plus]
  rfl

theorem Buffers.source (h : Buffers lo n p) (fit : p.fits) : Span lo n p.source 16 := by
  rw [p.sourceAt]
  unfold Args.fits at fit
  exact segment h.packet (by omega) (by omega)

theorem Buffers.keyAt (h : Buffers lo n p) : p.hp.key.toNat = p.keys.toNat+32 :=
  index h.key.bound (i:=32) (by decide)

theorem Buffers.sampleAt (h : Buffers lo n p) : p.hp.sample.toNat = p.work.toNat+3368 :=
  index h.work.bound (i:=3368) (by decide)

theorem Buffers.maskAt (h : Buffers lo n p) : p.hp.mask.toNat = p.work.toNat+3384 :=
  index h.work.bound (i:=3384) (by decide)

theorem Buffers.scratch (h : Buffers lo n p) : Span lo n p.hp.sample 32 :=
  segment h.work (i:=3368) (by decide) (by decide)

theorem Buffers.inWork (h : Buffers lo n p) (hit : within p.hp.sample 32 a) :
    within p.work 3400 a :=
  subrange h.work.bound (i:=3368) (j:=32) (by decide) hit

theorem Buffers.keyOutside (h : Buffers lo n p) (hit : within p.hp.key 16 a) :
    ¬within p.work 3400 a :=
  (h.keyFree _ (subrange h.key.bound (i:=32) (j:=16) (by decide) hit)).2

theorem Buffers.child (h : Buffers lo n p) (size : k ≤ n) :
    Quic.HpCore.Buffers lo k p.hp := by
  have shrink {x : Addr} (z : Span lo n x 16) : Span lo k x 16 :=
    ⟨z.bound,fun b hb hit => z.apart b hb (by unfold within at *;omega)⟩
  refine ⟨shrink (segment h.key (i:=32) (by decide) (by decide)),
    shrink (segment h.work (i:=3368) (by decide) (by decide)),
    shrink (segment h.work (i:=3384) (by decide) (by decide)),?_,?_,?_,?_⟩
  · intro b hit
    constructor
    · exact fun z => h.keyOutside z (subrange h.work.bound (i:=3384) (j:=16) (by decide) hit)
    · rw [within,h.maskAt] at hit
      rw [within,h.sampleAt]
      omega
  · rw [h.keyAt];have := h.keyAligned;omega
  · rw [h.sampleAt];have := h.workAligned;omega
  · rw [h.maskAt];have := h.workAligned;omega

structure Copied (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  bytes : ∀ i < 16, t (atByte p.hp.sample i) = m (atByte p.source i)
  frame : ∀ a, ¬within lo n a → ¬within p.hp.sample 16 a → t a = m a

def block (p : Args) (m : Reader) :=
  Quic.HpMask.block (Quic.HpCore.read16 m p.hp.key) (sample (p.packet m) p.pn.toNat)

structure Masked (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  bytes : ∀ i : Fin 16, t (atByte p.hp.mask i.val) = (block p m)[i].toBitVec
  frame : ∀ a, ¬within lo n a → ¬within p.hp.sample 32 a → t a = m a

theorem Copied.masked (h : Buffers lo n p) (c : Copied lo n p m t) (smaller : k ≤ n)
    (out : Quic.HpCore.Post lo k p.hp t u) : Masked lo n p m u := by
  have g := h.child (Nat.le_refl n)
  have key : Quic.HpCore.read16 t p.hp.key = Quic.HpCore.read16 m p.hp.key := by
    ext i hi
    simp only [Quic.HpCore.read16,Vector.getElem_ofFn]
    rw [c.frame _ (g.key.away hi) (fun hit => h.keyOutside (inside g.key.bound hi)
      (subrange h.work.bound (i:=3368) (j:=16) (by decide) hit))]
  have counter : Quic.HpCore.read16 t p.hp.sample = sample (p.packet m) p.pn.toNat := by
    ext i hi
    simp only [Quic.HpCore.read16,sample,Vector.getElem_ofFn,Args.packet]
    rw [c.bytes i hi,p.sourceAt,plus]
  constructor
  · intro i
    rw [out.1,Quic.HpCore.expected,key,counter]
    rfl
  · intro a off free
    rw [within,h.sampleAt] at free
    exact (out.2 a (by unfold within at off ⊢;omega) (by rw [within,h.maskAt];omega)).trans
      (c.frame a off (by rw [within,h.sampleAt];omega))

end Quic.Unprotect
