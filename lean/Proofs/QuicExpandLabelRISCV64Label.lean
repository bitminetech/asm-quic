import Proofs.QuicExpandLabelRISCV64Text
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


variable {bs : List UInt8}

def labelLen (s : RAMMachine) := (pointers s).labelLen.toNat
def ctxLen (s : RAMMachine) := (pointers s).contextLen.toNat
def infoLen (s : RAMMachine) := 9 + labelLen s + 1 + ctxLen s

theorem Entry.labels (e : Entry p base s perm) : RISCV64.labelLen s ≤ 32 := e.buffers.labelLen
theorem Entry.contexts (e : Entry p base s perm) : ctxLen s ≤ 32 := e.buffers.contextLen

theorem Part.copy (h : Part p s t i bs) (e : Entry p base s perm) (site : Site pc)
    (pos : At p base s t pc) (endPtr : HasWord t 10 (offset (stack s) (192+ i)))
    (source : HasWord t 11 src) (size : HasWord t 12 (BitVec.ofNat 64 len))
    (r : Span (bottom s) 1520 src len) (read : ∀ a n, rangeAt src len a n → readAt p s a n)
    (b : len ≤ 32) (hi : i+len ≤ 80) :
    ∃ u, Path base t (copyLog base (stack s) (stack s) src pc (192+ i) len) u ∧
      At p base s u (pc+78) ∧ Part p s u (i+len) (bs ++ collect (view p s).byteAt src len) ∧
      HasWord u 10 (offset (stack s) (192+(i+len))) := by
  have g := inbound (off:=192+ i) e r read (by omega) (by omega) (by omega)
  obtain ⟨u,q,c⟩ := RISCV64.copy e site g ⟨pos,h.held,endPtr,source,size⟩
  have same : Same p s t u 192 i := c.same e (by omega) (by omega)
  have key := h.key.keep e (c.same e (by omega) (by omega))
  refine ⟨u,q,c.pos,⟨c.held,c.localMem e (by omega) h.outside,key,?_⟩,?_⟩
  · rw [collect_split,show atByte (infoPtr s) i = offset (stack s) (192+ i) from offsetPlus _ _ _,
      c.data e h.outside r]
    exact congrArg (· ++ collect (view p s).byteAt src len)
      ((same.bytes e (by decide) (Nat.le_refl _) (by omega)).trans h.data)
  · rw [← Nat.add_assoc];exact c.last

def labelBytes (p : Placement) (s : RAMMachine) :=
  tlsPrefix s ++ collect (view p s).byteAt (pointers s).label (labelLen s)

def labelLog (base : Address) (s : RAMMachine) :=
  prefixLog base s ++ ([quiet base 218,quiet base 222,quiet base 224] ++
    copyLog base (stack s) (stack s) (pointers s).label 226 201 (labelLen s))

theorem labelPath (e : Entry p base s perm) :
    ∃ u, Path base s (labelLog base s) u ∧ At p base s u 304 ∧
      Part p s u (9+labelLen s) (labelBytes p s) ∧
      HasWord u 10 (offset (stack s) (192+(9+labelLen s))) := by
  obtain ⟨t,q,a,h⟩ := prefixPath e
  obtain ⟨p218,b⟩ := a.addi e h.held.infoPtr (.inr (valid 24 (by decide))) 10 (valid 10 (by decide)) 9 site218
  rw [show infoPtr s + sign_extend (m:=64) (9 : BitVec 12) = offset (stack s) 201
    from addOffset _ _ 9] at p218 b
  have f := h.other b (by decide)
  obtain ⟨p222,c⟩ := b.addReg e (zero _) f.held.label (.inl rfl) (.inr (valid 18 (by decide)))
    11 (valid 11 (by decide)) site222
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p222 c
  have g := f.other c (by decide)
  obtain ⟨p224,d⟩ := c.addReg e (zero _) g.held.labelLen (.inl rfl) (.inr (valid 19 (by decide)))
    12 (valid 12 (by decide)) site224
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p224 d
  have z := g.other d (by decide)
  have count := written d (by decide)
  have size : (pointers s).labelLen = BitVec.ofNat 64 (labelLen s) := by
    rw [labelLen,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  conv at count => rhs; rw [size]
  obtain ⟨u,r,site,part,last⟩ := z.copy e (.inr (.inl rfl)) d
    (carried d (carried c (written b (by decide)) (by decide)) (by decide))
    (carried d (written c (by decide)) (by decide)) count e.buffers.label
    (fun _ _ x => .inr (.inr (.inl x))) e.labels (by have := e.labels;omega)
  exact ⟨u,q.trans ((p218.trans (p222.trans p224)).trans r),site,part,last⟩

end Quic.ExpandLabel.RISCV64
