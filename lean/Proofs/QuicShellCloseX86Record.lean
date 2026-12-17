import Proofs.QuicShellCloseX86Native

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false


def output (p : Key) (i : Nat) := plus p.ctx (24+40*i)

theorem outEq (p : Key) (i : Nat) : p.slot i+8 = output p i := by
  unfold output Key.slot plus
  rw [BitVec.add_assoc,show (8 : Word) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add,show 16+40*i+8 = 24+40*i by omega]

theorem outHigh (p : Key) (i : Nat) : p.slot i+12 = output p i+4 := by
  rw [← outEq,BitVec.add_assoc];rfl

theorem outRoom (g : Geometry (profile os) p) (hi : i < 4) :
    inside p.context (output p i) 8 :=
  inside_offset g.context (d := 24+40*i) (by change _ ≤ p.extent;have := g.extent;omega) (by decide)

theorem upperNat (g : Geometry (profile os) p) (hi : i < 4) :
    (output p i+4).toNat = (output p i).toNat+4 := by
  have fits : (Region.mk (output p i) 8).Valid := Nat.le_trans (outRoom g hi).2 g.context
  exact offset_nat fits (d := 4) (w := 4) (by change 4+4 ≤ 8;decide) (by decide)

theorem upperRoom (g : Geometry (profile os) p) (hi : i < 4) :
    inside p.context (output p i+4) 4 := by
  obtain ⟨lo,hi'⟩ := outRoom g hi
  unfold inside
  rw [upperNat g hi]
  omega

theorem reportValid (g : Geometry (profile os) p) (hi : i < 4) :
    (p.report (profile os) i).Valid := by
  have fits : (output p i).toNat+8 ≤ 2^64 := Nat.le_trans (outRoom g hi).2 g.context
  simp only [Region.Valid,Key.report,outEq]
  split <;> omega

theorem preserveHalf (g : Geometry (profile os) p) (hi : i < 4) (f : Before os p m z) :
    half z (output p i) = half m (output p i) := by
  rw [← (halves _ _).1,← (halves _ _).1,MemoryFrame.read64 f _
    (fun _ hj => g.apart _ (offset_in g.context (outRoom g hi) hj))]

theorem differentHalf (a : Word) (j k : Nat) (hj : j < 4) (hk : k < 4) :
    a + BitVec.ofNat 64 j ≠ a + 4 + BitVec.ofNat 64 k := by
  have sj : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have sk : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)
  intro eq
  have eb := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_add,sj,sk] at eb
  change _ = ((a.toNat+4)%2^64+k)%2^64 at eb
  omega

theorem preserveLow (a : Word) (f : MemoryFrame
    (fun x => ∃ k < 4, x = a+4+BitVec.ofNat 64 k) m z) :
    half z a = half m a := by
  have off (j : Nat) (hj : j < 4) : ¬ ∃ k < 4, a+BitVec.ofNat 64 j = a+4+BitVec.ofNat 64 k :=
    fun ⟨k,hk,bad⟩ => differentHalf a j k hj hk bad
  unfold half;rw [MemoryFrame.readN f a 4 off]

abbrev Local (os : OS) (p : Key) (i : Nat) := MemoryFrame (scope os p i)

theorem fromStack (f : Before os p m z) : Local os p i m z :=
  MemoryFrame.weaken f (fun _ => Or.inl)

theorem Active.store (g : Geometry (profile os) p) (h : Active os p s n i k u)
    (hi : i < n) (small : i < 4) {a : Address} {w : Nat}
    (ctx : inside p.context a w) (report : inside (p.report (profile os) i) a w)
    (f : MemoryFrame (fun x => ∃ j < w, x = a+BitVec.ofNat 64 j) u.mem t.mem)
    (live : t.ms = none) (sp : t.regs.rsp = u.regs.rsp)
    (regs : t.regs = u.regs) (df : t.flags.df = u.flags.df)
    (fs : t.fsBase = u.fsBase) (gs : t.gsBase = u.gsBase) (csr : t.mxcsr = u.mxcsr) :
    Active os p s n i k t ∧ Local os p i u.mem t.mem := by
  have cm := MemoryFrame.weaken f (more := p.context.Contains)
    (fun _ ⟨_,hj,hx⟩ => hx.symm ▸ offset_in g.context ctx hj)
  have rm := MemoryFrame.weaken f (more := (p.report (profile os) i).Contains)
    (fun _ ⟨_,hj,hx⟩ => hx.symm ▸ offset_in (reportValid g small) report hj)
  have frame : MemoryFrame (p.changed (profile os) n) s.mem t.mem :=
    MemoryFrame.trans h.frame (MemoryFrame.weaken rm (fun _ hx => .inr (.inr ⟨i,hi,hx⟩)))
  have broad : Frame os p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken cm (fun _ => Or.inr))
  have saved := Stored.extend g h.stored (MemoryFrame.weaken cm (fun _ => Or.inr))
  refine ⟨?_,MemoryFrame.weaken rm (fun _ hx => .inr (.inr ⟨small,hx⟩))⟩
  exact ⟨⟨frame,broad,saved,live,sp.trans h.sp,df.trans h.df,fs.trans h.fs,gs.trans h.gs,
    by rw [csr,h.csr]⟩,by rw [regs,h.ctx],by rw [regs,h.cursor],by rw [regs,h.left]⟩

end Quic.ShellClose.X86_64
