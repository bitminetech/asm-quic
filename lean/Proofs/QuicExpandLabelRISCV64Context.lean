import Proofs.QuicExpandLabelRISCV64Label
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


def parameters (p : Placement) (s : RAMMachine) := input (pointers s) (view p s).byteAt

theorem size (p : Placement) (s : RAMMachine) : (encode (parameters p s)).length = infoLen s := by
  rw [encodedLength]
  simp only [parameters,input,collect_size,infoLen,labelLen,ctxLen]
  omega

theorem encoded (p : Placement) (s : RAMMachine) : encode (parameters p s) =
    labelBytes p s ++ [UInt8.ofNat (ctxLen s)] ++
      collect (view p s).byteAt (pointers s).context (ctxLen s) := by
  simp only [encode,parameters,input,collect_size];rfl

def contextLog (base : Address) (s : RAMMachine) :=
  labelLog base s ++ ([touch base 304 true (offset (stack s) (192+(9+labelLen s))) 1,
    quiet base 308,quiet base 310,quiet base 312] ++
    copyLog base (stack s) (stack s) (pointers s).context 314 (192+(9+labelLen s+1)) (ctxLen s))

theorem contextPath (e : Entry p base s perm) :
    ∃ u, Path base s (contextLog base s) u ∧ At p base s u 392 ∧
      Part p s u (infoLen s) (encode (parameters p s)) ∧
      HasWord u 10 (offset (stack s) (192+ infoLen s)) := by
  obtain ⟨t,q,a,k,ptr⟩ := labelPath e
  have l := e.labels
  obtain ⟨p304,v⟩ := a.store1 e ptr k.held.contextLen (.inr (valid 10 (by decide)))
    (.inr (valid 21 (by decide))) 0 site304
    (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp)
    (byteGrant p s (i:=9+labelLen s) (by omega)) (by omega)
  have obs : observe (offset base 304) 304 t =
      touch base 304 true (offset (stack s) (192+(9+labelLen s))) 1 := by
    rw [← reg10 ptr];rfl
  rw [obs] at p304
  have h := k.append e _ (by omega) v
  obtain ⟨p308,b⟩ := v.addi e ptr.stored (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 1 site308
  rw [show offset (stack s) (192+(9+labelLen s)) + sign_extend (m:=64) (1 : BitVec 12) =
    offset (stack s) (192+(9+labelLen s+1)) from incCursor _ _ _ 1] at p308 b
  have f := h.other b (by decide)
  obtain ⟨p310,c⟩ := b.addReg e (zero _) f.held.context (.inl rfl) (.inr (valid 20 (by decide)))
    11 (valid 11 (by decide)) site310
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p310 c
  have g := f.other c (by decide)
  obtain ⟨p312,d⟩ := c.addReg e (zero _) g.held.contextLen (.inl rfl) (.inr (valid 21 (by decide)))
    12 (valid 12 (by decide)) site312
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p312 d
  have z := g.other d (by decide)
  have count := written d (by decide)
  have size : (pointers s).contextLen = BitVec.ofNat 64 (ctxLen s) := by
    rw [ctxLen,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  conv at count => rhs; rw [size]
  obtain ⟨u,r,site,part,last⟩ := z.copy e (.inr (.inr (.inl rfl))) d
    (carried d (carried c (written b (by decide)) (by decide)) (by decide))
    (carried d (written c (by decide)) (by decide)) count e.buffers.context
    (fun _ _ x => .inr (.inr (.inr x))) e.contexts (by have := e.labels;have := e.contexts;omega)
  rw [encoded,← show UInt8.ofBitVec ((pointers s).contextLen.setWidth 8) =
    UInt8.ofNat (ctxLen s) from byteValue _]
  exact ⟨u,q.trans ((p304.trans (p308.trans (p310.trans p312))).trans r),site,part,last⟩

#print axioms contextPath
end Quic.ExpandLabel.RISCV64
