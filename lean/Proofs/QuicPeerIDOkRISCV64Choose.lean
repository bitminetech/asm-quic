import Proofs.QuicPeerIDOkRISCV64Push


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {off off' i j k n : Nat} {next v x y : Address}

theorem written (_pos : At p base s (set t next k v) off') (nz : k ≠ 0) :
    HasWord (set t next k v) k v := wrote _ _ _ _ nz

theorem carried (_pos : At p base s (set t next k v) off') (h : HasWord t j x)
    (ne : xreg j ≠ xreg k) : HasWord (set t next k v) j x := h.keep ne

theorem tlsWord (e : Entry p base s perm) (h : Frame s t (writes p s))
    (i : Nat) (hi : i+8 ≤ 704) :
    mappedBytes (view p t) (offset (tls s) i) 8 = mappedBytes (view p s) (offset (tls s) i) 8 := by
  apply mapped_agrees
  intro j hj
  rw [addOffset]
  exact view_agrees h _ (e.tlsSep _ (by omega))

theorem tlsAligned (e : Entry p base s perm) (i : Nat) (hi : i+8 ≤ 704) (al : i%8 = 0) :
    (offset (tls s) i).toNat % 8 = 0 := by
  have endTls := e.tlsEnd
  have start := e.tlsAligned
  rw [offset,offset_nat _ _ (by omega)]
  omega

theorem tlsGrant (e : Entry p base s perm) (i : Nat) (hi : i+8 ≤ 704) (al : i%8 = 0) :
    readAt s (offset (tls s) i) 8 :=
  .inr (.inr ⟨.inr rfl,i,hi,rfl,tlsAligned e i hi al⟩)

structure Chosen (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t (if 42 < size p s then 132 else 40)
  sp : HasWord t 2 (stack s)
  bp : HasWord t 18 (tls s)
  len : HasWord t 19 (BitVec.ofNat 64 (size p s))
  init : Native.Initialized t
  slots : Slots p s t

def pre (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
    [⟨offset base 28,fetchWidth (offset base 28) 28,[(.read,tls s+312,8)]⟩,quiet base 32,quiet base 36]

private theorem afterBranch {q : Prop} [Decidable q]
    (r2 : HasWord t 2 (stack s)) (r18 : HasWord t 18 (tls s))
    (count : HasWord t 19 (BitVec.ofNat 64 (size p s)))
    (init : Native.Initialized t) (slots : Slots p s t)
    (a : At p base s (if q then jumped t x y else skipped t x)
      (if 42 < size p s then 132 else 40)) :
    Chosen p base s (if q then jumped t x y else skipped t x) := by
  by_cases hq : q
  · rw [if_pos hq] at a ⊢
    refine ⟨a,r2.jump,r18.jump,count.jump,?_,slots⟩
    unfold jumped stage
    repeat apply Native.initialized_put
    exact init
  · rw [if_neg hq] at a ⊢
    refine ⟨a,r2.skip,r18.skip,count.skip,?_,slots⟩
    unfold skipped stage
    repeat apply Native.initialized_put
    exact init

theorem choose (e : Entry p base s perm) :
    ∃ t, Path base s (pre base s) t ∧ Chosen p base s t := by
  obtain ⟨v,path,h⟩ := pushAll e (Nat.le_refl 13)
  have bp : HasWord v 18 (tls s) := h.regs 3 (by decide)
  obtain ⟨p28,a32⟩ := h.pos.load8 e bp (.inr (valid 18 (by decide))) 19 (valid 19 (by decide))
    312 site28 (show tls s + sign_extend (m:=64) (312 : BitVec 12) = offset (tls s) 312 from rfl) (tlsGrant e 312 (by decide) (by decide)) (tlsAligned e 312 (by decide) (by decide))
  have same := tlsWord e h.pos.frame 312 (by decide)
  rw [same] at p28 a32
  have obs : observe (offset base 28) 28 v =
      ⟨offset base 28,fetchWidth (offset base 28) 28,[(.read,tls s+312,8)]⟩ := by
    rw [← reg18 bp];rfl
  rw [show 2+2*13 = (28 : Nat) from rfl,obs] at p28
  obtain ⟨p32,a36⟩ := a32.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 42 site32
  have limit := written a36 (by decide)
  have count := carried a36 (written a32 (by decide)) (by decide)
  have dest : offset base 36 + sign_extend (m:=64) (96 : BitVec 13) = offset base 132 := by
    rw [offset,BitVec.add_assoc];rfl
  obtain ⟨p36,a⟩ := a36.bltu e limit (.inr (valid 5 (by decide))) count (.inr (valid 19 (by decide)))
    96 site36 dest (by decide)
  have r2 := carried a36 (carried a32 h.sp (by decide)) (by decide)
  have r18 := carried a36 (carried a32 bp (by decide)) (by decide)
  have countEq : (0#64 + sign_extend (m:=64) (42 : BitVec 12)).toNat = 42 := rfl
  simp only [countEq,decide_eq_true_eq] at p36 a
  have len : mappedBytes (view p s) (offset (tls s) 312) 8 = BitVec.ofNat 64 (size p s) := by
    rw [size,BitVec.ofNat_toNat];rfl
  have c := (congrArg (HasWord _ 19) len).mp count
  refine ⟨_,path.trans (p28.trans (p32.trans p36)),afterBranch r2 r18 c ?_ ?_ a⟩
  · unfold set stage
    repeat apply Native.initialized_put
    exact h.init
  · exact h.slots

end Quic.PeerIDOk.RISCV64
