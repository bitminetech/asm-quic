import Proofs.QuicSendVNRISCV64Obs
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


structure Sized (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 52
  sp : HasWord t 2 (stack s)
  header : HasWord t 18 (pointers s).header
  event : HasWord t 21 (pointers s).event
  node : HasWord t 25 (pointers s).node
  scratch : HasWord t 26 (pointers s).scratch
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t
  size : HasWord t 19 (BitVec.ofNat 64 (packetSize (data p s).d (data p s).s))
  kind : HasWord t 10 1
  amount : HasWord t 11 (BitVec.ofNat 64 (data p s).size)

def pre (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
  [quiet base 28,touch base 30 false ((pointers s).header+8) 8,
    touch base 34 false ((pointers s).header+24) 8,quiet base 38,quiet base 42,quiet base 44,
    quiet base 48,quiet base 50]

theorem sizes (e : Entry p base s perm) : ∃ t, Path base s (pre base s) t ∧ Sized p base s t := by
  obtain ⟨v,path,h⟩ := pushAll e (Nat.le_refl 13)
  have ev : HasWord v 21 (pointers s).event := h.regs 6 (by decide)
  have nd : HasWord v 25 (pointers s).node := h.regs 10 (by decide)
  have sc : HasWord v 26 (pointers s).scratch := h.regs 11 (by decide)
  obtain ⟨p28,a30⟩ := h.pos.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 10 (by decide)))
    18 (valid 18 (by decide)) site28
  rw [show (0 : Address) + (pointers s).header = (pointers s).header by bv_omega] at p28 a30
  have bp := written a30 (by decide)
  obtain ⟨p30,a34⟩ := a30.load8 e bp (.inr (valid 18 (by decide))) 5 (valid 5 (by decide))
    8 site30 (show (pointers s).header + sign_extend (m:=64) (8 : BitVec 12) =
      offset (pointers s).header 8 from rfl) (headerRead e (by decide) (by decide))
      (alignedOffset _ e.geometry.headerAlign _ (by decide))
  rw [a30.read e e.geometry.header (by decide)] at p30 a34
  have bp' := carried a34 bp (by decide)
  obtain ⟨p34,a38⟩ := a34.load8 e bp' (.inr (valid 18 (by decide))) 6 (valid 6 (by decide))
    24 site34 (show (pointers s).header + sign_extend (m:=64) (24 : BitVec 12) =
      offset (pointers s).header 24 from rfl) (headerRead e (by decide) (by decide))
      (alignedOffset _ e.geometry.headerAlign _ (by decide))
  rw [a34.read e e.geometry.header (by decide)] at p34 a38
  obtain ⟨p38,a42⟩ := a38.addReg e (carried a38 (written a34 (by decide)) (by decide))
    (written a38 (by decide)) (.inr (valid 5 (by decide))) (.inr (valid 6 (by decide)))
    19 (valid 19 (by decide)) site38
  obtain ⟨p42,a44⟩ := a42.addi e (written a42 (by decide)) (.inr (valid 19 (by decide)))
    19 (valid 19 (by decide)) 11 site42
  obtain ⟨p44,a48⟩ := a44.addi e (written a44 (by decide)) (.inr (valid 19 (by decide)))
    11 (valid 11 (by decide)) 71 site44
  obtain ⟨p48,a50⟩ := a48.andi e (written a48 (by decide)) (valid 11 (by decide)) (-8) site48
  obtain ⟨p50,a52⟩ := a50.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 1 site50
  rw [obs30 base bp] at p30
  rw [obs34 base bp'] at p34
  have trace := path.trans (p28.trans (p30.trans (p34.trans (p38.trans (p42.trans (p44.trans (p48.trans (p50))))))))
  refine ⟨_,?_,⟨a52,carried a52 (carried a50 (carried a48 (carried a44 (carried a42 (carried a38 (carried a34 (carried a30 (h.sp) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a52 (carried a50 (carried a48 (carried a44 (carried a42 (carried a38 (bp') (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a52 (carried a50 (carried a48 (carried a44 (carried a42 (carried a38 (carried a34 (carried a30 (ev) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a52 (carried a50 (carried a48 (carried a44 (carried a42 (carried a38 (carried a34 (carried a30 (nd) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    carried a52 (carried a50 (carried a48 (carried a44 (carried a42 (carried a38 (carried a34 (carried a30 (sc) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
    ?_,⟨a52.frame.1,h.frame.2⟩,h.slots,?_,written a52 (by decide),?_⟩⟩
  · unfold pre
    exact trace
  · apply initializedSet
    apply initializedSet
    apply initializedSet
    apply initializedSet
    apply initializedSet
    apply initializedSet
    apply initializedSet
    apply initializedSet
    exact h.init
  · have eq : BitVec.ofNat 64 (packetSize (data p s).d (data p s).s) =
        rd p s (offset (pointers s).header 8) + rd p s (offset (pointers s).header 24) + 11 :=
      (packetWord _ _).symm
    rw [eq]
    exact carried a52 (carried a50 (carried a48 (written a44 (by decide)) (by decide)) (by decide)) (by decide)
  · have eq : BitVec.ofNat 64 (data p s).size =
        (rd p s (offset (pointers s).header 8) + rd p s (offset (pointers s).header 24) + 11 + 71) &&& (-8) :=
      (sizeWord _ _).symm
    rw [eq]
    exact carried a52 (written a50 (by decide)) (by decide)

#print axioms sizes
end Quic.SendVN.RISCV64
