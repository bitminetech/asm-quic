import Proofs.QuicSendVNRISCV64Region
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

theorem Draw.stackNat (h : Draw p base s t) (e : Entry p base s perm) :
    (Quic.Random.RISCV64.stack t).toNat = (stackPointer s).toNat-384 := by
  have := e.lower
  rw [h.stackEq,BitVec.toNat_sub,RISCV64.stackNat e];simp;omega

theorem Draw.noDeep (h : Draw p base s t) (e : Entry p base s perm) (hi : i < 224) :
    ¬ owns p (Quic.Random.RISCV64.stack t-480) 480 (p.physical (offset (Quic.Random.RISCV64.stack t) i)).toNat := by
  have := e.lower
  have st := h.stackNat e
  have sub : (Quic.Random.RISCV64.stack t-480).toNat = (Quic.Random.RISCV64.stack t).toNat-480 := by
    rw [BitVec.toNat_sub];simp;omega
  apply e.outside (by omega) (fun _ owned => h.scope e (.inr (.inl (.inl owned))))
  unfold Outside
  rw [offset,offset_nat _ _ (by omega)]
  omega

theorem Draw.digestSep (h : Draw p base s t) (e : Entry p base s perm) (hi : i < 32) :
    ¬ owns p (Quic.Random.RISCV64.stack t-480) 480 (p.physical (offset (Quic.Random.RISCV64.digestPtr t) i)).toNat := by
  rw [show Quic.Random.RISCV64.digestPtr t = offset (Quic.Random.RISCV64.stack t) 176 from rfl,plus]
  exact h.noDeep e (by omega)

theorem Draw.outerSep (h : Draw p base s t) (e : Entry p base s perm) (hi : i < 224)
    (sep : i < 176 ∨ 208 ≤ i) :
    ¬ Quic.Random.RISCV64.inner p t (p.physical (offset (Quic.Random.RISCV64.stack t) i)).toNat := by
  have := e.lower
  have st := h.stackNat e
  have dig : (Quic.Random.RISCV64.digestPtr t).toNat = (Quic.Random.RISCV64.stack t).toNat+176 :=
    offset_nat _ 176 (by omega)
  intro own
  rcases own with left|right
  · exact h.noDeep e hi left
  apply e.outside (by omega : (Quic.Random.RISCV64.digestPtr t).toNat+32 ≤ 2^64)
    (fun _ hit => h.scope e (.inr (.inl (.inr hit)))) _ right
  unfold Outside
  rw [offset,offset_nat _ _ (by omega)]
  omega

theorem Draw.counterSep (h : Draw p base s t) (e : Entry p base s perm) (hi : i < 8) :
    let j := (p.physical (offset (Quic.Random.RISCV64.counter t) i)).toNat
    ¬Quic.Random.RISCV64.outer p t j ∧ ¬Quic.Random.RISCV64.inner p t j ∧ ¬owns p (Quic.Random.RISCV64.dst t) (Quic.Random.RISCV64.size t) j := by
  rw [h.counter]
  have a := e.geometry.node.word 256 (by decide) i hi
  have sep := (e.stackSep a.1).2
  have list := e.outside e.geometry.queue.bound (fun _ x => .inr (.inr (.inr x))) a.2.1
  exact ⟨fun x => sep (h.outer x),fun x => sep (h.inner x),fun x => list (h.target e x)⟩

theorem Draw.dstSep (h : Draw p base s t) (e : Entry p base s perm) (hi : i < Quic.Random.RISCV64.size t) :
    let j := (p.physical (offset (Quic.Random.RISCV64.dst t) i)).toNat
    ¬Quic.Random.RISCV64.outer p t j ∧ ¬Quic.Random.RISCV64.inner p t j ∧ ¬owns p (Quic.Random.RISCV64.counter t) 8 j := by
  rw [h.size] at hi
  rw [h.dst,h.counter]
  have a := (e.geometry.slot h.reserved.room).dstSlice.get i hi
  have sep := (e.stackSep a.1).2
  exact ⟨fun x => sep (h.outer x),fun x => sep (h.inner x),
    e.outside (by rw [e.geometry.ctrNat];exact e.geometry.node.bound) (fun _ x => .inr (.inr (.inl x))) a.2.1⟩

theorem Draw.write (h : Draw p base s t) (e : Entry p base s perm) (ok : Quic.Random.RISCV64.writeAt t a n) :
    writeAt p s a n := by
  rcases ok with ⟨rfl,j,hj,rfl⟩|⟨rfl,rfl⟩|⟨w,j,hj,rfl,al⟩
  · rw [h.stackEq];exact .inr (.inl ⟨rfl,j,hj,rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl,h.counter⟩))
  · rw [h.size] at hj
    have j0 : j = 0 := by omega
    subst j
    have eq : offset (Quic.Random.RISCV64.dst t) 0 = offset (data p s).slot 64 := by
      rw [h.dst];simp [offset]
    rw [eq] at al ⊢
    have sl := e.geometry.slot h.reserved.room
    exact queueWrite sl (by have := sl.low;omega) w al

theorem Draw.read (h : Draw p base s t) (e : Entry p base s perm) (ok : Quic.Random.RISCV64.readAt t a n) :
    readAt p s a n := by
  rcases ok with ⟨rfl,j,hj,rfl⟩|⟨rfl,j,hj,rfl⟩|⟨rfl,j,hj,rfl⟩
  · rw [h.stackEq];exact .inr (.inl ⟨rfl,j,hj,rfl⟩)
  · rw [h.key]
    have align := alignedOffset _ e.geometry.nodeAlign 224 (by decide)
    exact .inr (.inr (.inr (.inl ⟨.inr rfl,8 * j,by omega,rfl,alignedOffset _ align _ (by omega)⟩)))
  · rw [h.digest];exact .inr (.inr (.inl ⟨rfl,j,hj,rfl⟩))

end Quic.SendVN.RISCV64
