import Proofs.QuicPeerIDOkRISCV64Core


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


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

structure Fixed (p : Placement) (base : Address) (s t : RAMMachine) (pc : Nat) : Prop where
  pos : At p base s t pc
  sp : HasWord t 2 (stack s)
  bp : HasWord t 18 (tls s)
  len : HasWord t 19 (BitVec.ofNat 64 (size p s))
  init : Native.Initialized t
  slots : Slots p s t

theorem Fixed.temp (h : Fixed p base s t pc) (pos : At p base s (set t next i v) pc2)
    (a : xreg 2 ≠ xreg i) (b : xreg 18 ≠ xreg i) (c : xreg 19 ≠ xreg i) :
    Fixed p base s (set t next i v) pc2 := by
  refine ⟨pos,h.sp.keep a,h.bp.keep b,h.len.keep c,?_,h.slots⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Fixed.save (h : Fixed p base s t pc) (e : Entry p base s perm)
    (pos : At p base s (store p t next (slot s i) 8 v) pc2)
    (lo : 13 ≤ i) (hi : i < 46) : Fixed p base s (store p t next (slot s i) 8 v) pc2 :=
  ⟨pos,h.sp.stored,h.bp.stored,h.len.stored,initializedStore h.init,Slots.save e h.slots lo hi⟩

theorem Fixed.byte {d : BitVec 8} (h : Fixed p base s t pc) (e : Entry p base s perm)
    (pos : At p base s (store p t next (cursor s i) 1 d) pc2)
    (lo : 104 ≤ i) (hi : i < 368) : Fixed p base s (store p t next (cursor s i) 1 d) pc2 := by
  refine ⟨pos,h.sp.stored,h.bp.stored,h.len.stored,?_,?_⟩
  · apply Native.initialized_put
    intro r hr hn hs
    rw [patch_regs]
    exact Native.initialized_put h.init .nextPC next r hr hn hs
  · intro j hj
    refine Eq.trans ?_ (h.slots _ hj)
    apply mapped_agrees
    intro k hk
    apply outside e (.inr ⟨rfl,i,hi,rfl⟩)
    intro l hl
    change offset (slot s j) k ≠ offset (cursor s i) l
    rw [slot,cursor,plus,plus]
    exact offset_ne (by omega) (by omega) (by omega)

def Header (p : Placement) (s t : RAMMachine) (off : Nat) :=
  if off = 272 then
    (view p t).byteAt (cursor s 270) = 0 ∧
    (view p t).byteAt (cursor s 271) = (BitVec.ofNat 64 (size p s)).setWidth 8
  else
    rd p t (slot s 14) = 152 ∧ rd p t (slot s 15) = 24 ∧
    rd p t (slot s 16) = BitVec.ofNat 64 (size p s)

theorem Keep.header (h : Keep p s z t off k) (hdr : Header p s z off) : Header p s t off := by
  unfold Header at *
  by_cases eq : off = 272
  · rw [if_pos eq] at hdr ⊢
    exact ⟨(h.prefixKept _ (by omega)).trans hdr.1,(h.prefixKept _ (by omega)).trans hdr.2⟩
  · rw [if_neg eq] at hdr ⊢
    have same (i : Nat) (hi : i ≤ 16) : rd p t (slot s i) = rd p z (slot s i) := by
      apply mapped_agrees
      intro j hj
      have := h.lower
      rw [slot,addOffset]
      exact h.prefixKept _ (by omega)
    rw [same 14 (by decide),same 15 (by decide),same 16 (by decide)]
    exact hdr

theorem seenStack (h : HasWord t 2 (stack s)) (pc i n : Nat) (wr : Bool)
    (obs : ∀ u, observe (offset base pc) pc u = touch base pc wr (offset (reg u .x2) i) n) :
    observe (offset base pc) pc t = touch base pc wr (cursor s i) n := by
  rw [obs,reg2 h];rfl

def shortLog (base : Address) (s : RAMMachine) :=
  [touch base 40 true (cursor s 270) 1,touch base 44 true (cursor s 271) 1]

theorem shortHeader (e : Entry p base s perm) (h : Fixed p base s t 40) :
    ∃ u, Path base t (shortLog base s) u ∧ Fixed p base s u 48 ∧ Header p s u 272 := by
  have ok : writeAt s (cursor s 270) 1 := .inr ⟨rfl,270,by decide,rfl⟩
  have ok' : writeAt s (cursor s 271) 1 := .inr ⟨rfl,271,by decide,rfl⟩
  obtain ⟨p0,a⟩ := h.pos.store1 e h.sp (zero _) (.inr (valid 2 (by decide))) (.inl rfl) 270 site40 (d:=cursor s 270) rfl ok (by omega)
  have g := h.byte e a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.store1 e g.sp g.len (.inr (valid 2 (by decide))) (.inr (valid 19 (by decide))) 271 site44 (d:=cursor s 271) rfl ok' (by omega)
  rw [seenStack (base:=base) h.sp 40 270 1 true (fun _ => rfl)] at p0
  change Path base _ [observe (offset base 44) 44 _] _ at p1
  rw [seenStack (base:=base) g.sp 44 271 1 true (fun _ => rfl)] at p1
  refine ⟨_,p0.trans p1,g.byte e b (by decide) (by decide),?_⟩
  rw [Header,if_pos rfl]
  refine ⟨?_,storedByte _ _ _ _ _⟩
  rw [outside e ok',storedByte]
  · rfl
  · intro j hj
    rw [cursor,cursor,plus]
    exact offset_ne (by omega) (by omega) (by omega)

def longLog (base : Address) (s : RAMMachine) :=
  [touch base 132 true (cursor s 128) 8,quiet base 134,touch base 138 true (cursor s 112) 8,
    quiet base 140,touch base 142 true (cursor s 120) 8]

theorem longHeader (e : Entry p base s perm) (h : Fixed p base s t 132) :
    ∃ u, Path base t (longLog base s) u ∧ Fixed p base s u 144 ∧ Header p s u 136 := by
  obtain ⟨p0,a⟩ := h.pos.store8 e h.sp h.len (.inr (valid 2 (by decide))) (.inr (valid 19 (by decide)))
    128 site132 (d:=slot s 16) rfl (slotGrant _ (by decide)) (slotAligned e (by decide))
  have f := h.save e a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 152 site134
  have g := f.temp b (by decide) (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.store8 e g.sp (written b (by decide)) (.inr (valid 2 (by decide))) (.inr (valid 31 (by decide)))
    112 site138 (d:=slot s 14) rfl (slotGrant _ (by decide)) (slotAligned e (by decide))
  have j := g.save e c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.addi e (zero _) (.inl rfl) 31 (valid 31 (by decide)) 24 site140
  have k := j.temp d (by decide) (by decide) (by decide)
  obtain ⟨p4,l⟩ := d.store8 e k.sp (written d (by decide)) (.inr (valid 2 (by decide))) (.inr (valid 31 (by decide)))
    120 site142 (d:=slot s 15) rfl (slotGrant _ (by decide)) (slotAligned e (by decide))
  rw [seenStack (base:=base) h.sp 132 128 8 true (fun _ => rfl)] at p0
  change Path base _ [observe (offset base 138) 138 _] _ at p2
  rw [seenStack (base:=base) g.sp 138 112 8 true (fun _ => rfl)] at p2
  change Path base _ [observe (offset base 142) 142 _] _ at p4
  rw [seenStack (base:=base) k.sp 142 120 8 true (fun _ => rfl)] at p4
  refine ⟨_,p0.trans (p1.trans (p2.trans (p3.trans p4))),k.save e l (by decide) (by decide),?_⟩
  have value {t : RAMMachine} {pc i : Nat} {next : Address} {v : Address} (_ : At p base s (store p t next (slot s i) 8 v) pc)
      (hi : i < 46) : rd p (store p t next (slot s i) 8 v) (slot s i) = v :=
    storedWord e (slotGrant _ hi) _
  rw [Header,if_neg (by decide)]
  refine ⟨?_,value l (by decide),?_⟩
  · exact (slotOther e (i:=15) (j:=14) (by decide) (by decide) (by decide)).trans (value c (by decide))
  · exact (slotOther e (i:=15) (j:=16) (by decide) (by decide) (by decide)).trans
      ((slotOther e (i:=14) (j:=16) (by decide) (by decide) (by decide)).trans (value a (by decide)))

end Quic.PeerIDOk.RISCV64
