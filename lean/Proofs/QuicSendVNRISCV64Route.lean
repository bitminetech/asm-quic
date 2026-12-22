import Proofs.QuicSendVNRISCV64Socket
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

def routeLog (base sp : Address) (l : Layout) (ptr : Pointers) :=
  socketLog base l ptr ++ (copyLog base sp l (ptr.event+24) 102 24 32 ++ [touch base 172 true (l.slot+56) 8])

structure RoutedState (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 176
  held : Held p s t True
  reserved : Reserved (data p s) (view p s).byteAt (view p t).byteAt (stackFree s)
  prefixData : Prefix (data p s) (pointers s) (view p s).byteAt (view p t).byteAt

theorem route (e : Entry p base s perm) (pos : At p base s t 82)
    (h : Held p s t True) (ev : HasWord t 21 (pointers s).event)
    (res : Reserved (data p s) (view p s).byteAt (view p t).byteAt (stackFree s)) :
    ∃ u, Path base t (routeLog base (stack s) (data p s) (pointers s)) u ∧
      RoutedState p base s u := by
  obtain ⟨v,a,f,r,sock⟩ := socket e pos h ev res
  have sl := e.geometry.slot res.room
  obtain ⟨w,b,g⟩ := copy e (.inl rfl) (routeSpan e sl) f
  have copied := routeBytes sl (endian p s) (endian p v) sock g.bytes g.changed
  have reservation := r.update sl (i:=24) (n:=32) (by decide) (by unfold Layout.bodyEnd;omega) g.changed
  have hold : Held p s w True := ⟨g.held.sp,g.held.header,g.held.size,g.held.dst,g.held.node,
    fun _ => g.held.init rfl,g.held.slots⟩
  have lim : 56+8 ≤ (data p s).size := by have := sl.low;omega
  have align := alignedOffset _ sl.aligned 56 (by decide)
  have ok := queueWrite sl lim (.inr rfl) align
  have at172 : At p base s w 172 := g.pos
  obtain ⟨p172,a176⟩ := at172.store8 e hold.dst hold.size (.inr (valid 20 (by decide)))
    (.inr (valid 19 (by decide))) 56 site172 rfl ok align
  obtain ⟨j,c,word⟩ := heldWord a176 hold e sl lim ok
  rw [obs172 base hold.dst] at p172
  refine ⟨_,a.trans (b.trans p172),a176,j,
    reservation.update sl (by decide : 16 ≤ 56) (by unfold Layout.bodyEnd;omega) c,?_,?_⟩
  · exact (sl.unchanged (i:=16) (j:=40) (by omega) lim (.inl (by decide)) c).trans copied
  · exact word_read (endian _ _) word

theorem randomNat (e : Entry p base s perm) :
    (randomPC base).toNat = base.toNat - 45568 := by
  have := e.before
  rw [randomPC,BitVec.toNat_sub];simp;omega

theorem randomAligned (e : Entry p base s perm) :
    (randomPC base).toNat % 4 = 0 := by
  rw [randomNat e];have := e.aligned;omega

def drawLog (base : Address) :=
  [quiet base 176,quiet base 180,quiet base 182,quiet base 184]

structure Draw (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (randomPC base)
  ret : t.regs.get? .x1 = some (base+188)
  frame : Frame s t (writes p s)
  held : Held p s t True
  nonce : HasWord t 22 ((data p s).slot+64)
  arg : HasWord t 10 ((data p s).slot+64)
  len : HasWord t 11 1
  reserved : Reserved (data p s) (view p s).byteAt (view p t).byteAt (stackFree s)
  prefixData : Prefix (data p s) (pointers s) (view p s).byteAt (view p t).byteAt

theorem draw (e : Entry p base s perm) (h : RoutedState p base s t) :
    ∃ u, Path base t (drawLog base) u ∧ Draw p base s u := by
  obtain ⟨p176,a180⟩ := h.pos.addi e h.held.dst (.inr (valid 20 (by decide)))
    22 (valid 22 (by decide)) 64 site176
  obtain ⟨p180,a182⟩ := a180.addReg e (zero _) (written a180 (by decide)) (.inl rfl)
    (.inr (valid 22 (by decide))) 10 (valid 10 (by decide)) site180
  rw [show (0 : Address) + ((data p s).slot + sign_extend (m:=64) (64 : BitVec 12)) =
    (data p s).slot+64 by rw [show sign_extend (m:=64) (64 : BitVec 12) = 64 from rfl];bv_omega] at p180 a182
  obtain ⟨p182,a184⟩ := a182.addi e (zero _) (.inl rfl) 11 (valid 11 (by decide)) 1 site182
  obtain ⟨p184,pc,ret,frame⟩ := a184.call e (-45752) site184
    (show offset base 184 + (-45752 : BitVec 21).signExtend 64 = randomPC base by
      rw [offset,BitVec.add_assoc,randomPC,BitVec.sub_eq_add_neg];rfl) (by have := randomAligned e;omega)
  have held := heldSet a184 (heldSet a182 (heldSet a180 h.held (by decide)) (by decide)) (by decide)
  exact ⟨_,p176.trans (p180.trans (p182.trans p184)),pc,ret,frame,held.call,
    (carried a184 (carried a182 (written a180 (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a184 (written a182 (by decide)) (by decide)).call (by decide),
    (written a184 (by decide)).call (by decide),h.reserved,h.prefixData⟩

#print axioms route
#print axioms draw
end Quic.SendVN.RISCV64
