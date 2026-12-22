import Proofs.QuicInitialDeriveEncoding

namespace Quic.InitialDerive
open Quic.HkdfExtract (Addr atByte within plus Stack)
open Quic.ExpandLabel (Span)
variable {lo : Addr} {size depth base i j k n : Nat}

theorem inStack (g : Stack lo size) (le : i+j ≤ size) (a : Addr)
    (hit : within (atByte lo i) j a) : within lo size a := by
  have pos : i < size := by unfold within at hit;omega
  rw [within,g.index pos] at hit
  unfold within
  omega

theorem stackSpan (g : Stack lo size) (start : base < size) (stop : i < size)
    (fit : i+n ≤ size) (gap : base+depth ≤ i) :
    Span (atByte lo base) depth (atByte lo i) n := by
  have := g.fits
  constructor
  · rw [g.index stop]
    omega
  · intro a h
    rw [within,g.index stop] at h
    rw [within,g.index start]
    omega

theorem stackSlice (g : Stack lo size) (start : i < size)
    (fit : i+n ≤ size) (align : i%16 = 0) : Stack (atByte lo i) n := by
  refine ⟨?_,(g.mod16 start).trans align⟩
  rw [g.index start]
  have := g.fits
  omega

theorem localWorkspace (g : Stack lo size) (fit : k+64 ≤ size) :
    Workspace lo size (atByte lo k) (atByte lo (k+32)) := by
  constructor
  · intro i hi
    rw [plus]
    exact g.absolute (by omega)
  · exact inStack g (by omega)
  · intro i hi
    rw [plus,within,g.index (by omega),g.index (by omega)]
    omega

structure Allocation (lo : Addr) (size depth shift k : Nat) : Prop where
  stack : Stack lo size
  lower : shift < depth
  below : depth ≤ k
  room : k+64 ≤ size

namespace Allocation
variable {shift : Nat} {p : Args}

theorem workspace (g : Allocation lo size depth shift k) :
    Workspace lo size (atByte lo k) (atByte lo (k+32)) := localWorkspace g.stack g.room

theorem late (g : Allocation lo size depth shift k) (range : k ≤ i) (fit : i ≤ k+32) :
    Span lo depth (atByte lo i) 32 := by
  have := g.room
  have below := g.below
  simpa only [atByte,BitVec.add_zero] using
    (stackSpan (base:=0) (depth:=depth) (n:=32) (i:=i) g.stack
      (by omega) (by omega) (by omega) (by omega))

theorem early (g : Allocation lo size depth shift k) (range : k ≤ i) (fit : i ≤ k+32) :
    Span (atByte lo shift) (depth-shift) (atByte lo i) 32 := by
  have := g.room
  have below := g.below
  have lower := g.lower
  exact stackSpan g.stack (by omega) (by omega) (by omega) (by omega)

theorem nested (g : Allocation lo size depth shift k) (a : Addr)
    (hit : within (atByte lo shift) (depth-shift) a) : within lo size a := by
  have := g.room
  have below := g.below
  have lower := g.lower
  exact inStack g.stack (by omega) a hit

theorem expandArgs (g : Allocation lo size depth shift k) (b : Buffers lo size p) (side : Side) :
    Quic.ExpandLabel.Buffers (atByte lo shift) (depth-shift)
      (expand p (atByte lo k) (atByte lo (k+32)) side) :=
  b.expand (g.early (by omega) (by omega)) (g.early (by omega) (by omega)) g.nested side

theorem deriveArgs (g : Allocation lo size depth shift k) (b : Buffers lo size p) (side : Side) :
    Quic.DeriveKeys.Buffers lo depth (derive p (atByte lo (k+32)) side) := by
  have := g.room
  have below := g.below
  exact b.derive (by omega) g.workspace (g.late (by omega) (by omega)) side

end Allocation

theorem x86Layout (g : Stack lo 1936) : Allocation lo 1936 1536 96 1664 :=
  ⟨g,by decide,by decide,by decide⟩

theorem armLayout (g : Stack lo 1904) : Allocation lo 1904 1504 96 1600 :=
  ⟨g,by decide,by decide,by decide⟩

theorem riscvLayout (g : Stack lo 2048) : Allocation lo 2048 1632 112 1840 :=
  ⟨g,by decide,by decide,by decide⟩

#print axioms Allocation.expandArgs
#print axioms Allocation.deriveArgs

end Quic.InitialDerive
