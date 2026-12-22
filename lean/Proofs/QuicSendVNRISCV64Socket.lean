import Proofs.QuicSendVNRISCV64Copy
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

theorem heldWord (pos : At p base s (store p t next (offset (data p s).slot i) 8 v) pc)
    (h : Held p s t True) (e : Entry p base s perm) (sl : readySlot p s)
    (len : i+8 ≤ (data p s).size) (ok : writeAt p s (offset (data p s).slot i) 8) :
    let u := store p t next (offset (data p s).slot i) 8 v
    Held p s u True ∧
    Changed (stackFree s) (offset (data p s).slot i) 8 (view p t).byteAt (view p u).byteAt ∧
    rd p u (offset (data p s).slot i) = v := by
  obtain ⟨f,c⟩ := heldWrite pos h e sl len ok
  exact ⟨f,c,storedWord e ok _⟩

def socketLog (base : Address) (l : Layout) (ptr : Pointers) :=
  [touch base 82 false (ptr.event+16) 8,touch base 86 true (l.slot+16) 8,
    quiet base 90,quiet base 94,quiet base 98]

theorem socket (e : Entry p base s perm) (pos : At p base s t 82)
    (h : Held p s t True) (ev : HasWord t 21 (pointers s).event)
    (res : Reserved (data p s) (view p s).byteAt (view p t).byteAt (stackFree s)) :
    ∃ u, Path base t (socketLog base (data p s) (pointers s)) u ∧
      CopyArgs p base ((pointers s).event+24) s u 102 24 32 ∧
      Reserved (data p s) (view p s).byteAt (view p u).byteAt (stackFree s) ∧
      rd p u ((data p s).slot+16) = rd p s ((pointers s).event+16) := by
  have sl := e.geometry.slot res.room
  have al := alignedOffset _ e.geometry.eventAlign 16 (by decide)
  obtain ⟨p82,a86⟩ := pos.load8 e ev (.inr (valid 21 (by decide))) 5 (valid 5 (by decide))
    16 site82 (show (pointers s).event + sign_extend (m:=64) (16 : BitVec 12) =
      offset (pointers s).event 16 from rfl)
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr rfl,16,by decide,rfl,al⟩)))))) al
  rw [pos.read e e.geometry.event (by decide)] at p82 a86
  have f := heldSet a86 h (by decide)
  have lim : 16+8 ≤ (data p s).size := by have := sl.low;omega
  have align := alignedOffset _ sl.aligned 16 (by decide)
  have ok := queueWrite sl lim (.inr rfl) align
  obtain ⟨p86,a90⟩ := a86.store8 e f.dst (written a86 (by decide))
    (.inr (valid 20 (by decide))) (.inr (valid 5 (by decide))) 16 site86 rfl ok align
  obtain ⟨g,c,word⟩ := heldWord a90 f e sl lim ok
  obtain ⟨p90,a94⟩ := a90.addi e g.dst (.inr (valid 20 (by decide))) 10 (valid 10 (by decide)) 24 site90
  obtain ⟨p94,a98⟩ := a94.addi e (carried a94 (carried a86 ev (by decide)).stored (by decide))
    (.inr (valid 21 (by decide))) 11 (valid 11 (by decide)) 24 site94
  obtain ⟨p98,a102⟩ := a98.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 32 site98
  rw [obs82 base ev] at p82
  rw [obs86 base f.dst] at p86
  have held := heldSet a102 (heldSet a98 (heldSet a94 g (by decide)) (by decide)) (by decide)
  refine ⟨_,p82.trans (p86.trans (p90.trans (p94.trans p98))),
    ⟨a102,⟨held.sp,held.header,held.size,held.dst,held.node,fun _ => held.init trivial,held.slots⟩,
      carried a102 (carried a98 (written a94 (by decide)) (by decide)) (by decide),
      carried a102 (written a98 (by decide)) (by decide),written a102 (by decide)⟩,?_,word⟩
  exact res.update sl (by decide : 16 ≤ 16) (n:=8) (by unfold Layout.bodyEnd;omega) c

theorem routeSpan (e : Entry p base s perm) (sl : readySlot p s) :
    ReadSpan p s ((pointers s).event+24) 24 32 := by
  refine ⟨sl.route e.geometry,?_⟩
  rintro a n ⟨w,j,hj,rfl,al⟩
  refine .inr (.inr (.inr (.inr (.inr (.inl ⟨w,24+j,by omega,?_,al⟩)))))
  exact plus _ 24 j

theorem srcSpan (e : Entry p base s perm) (sl : readySlot p s) :
    ReadSpan p s (data p s).scid 70 (data p s).s :=
  ⟨sl.source e.geometry,fun _ _ x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))))⟩

theorem dstSpan (e : Entry p base s perm) (sl : readySlot p s) :
    ReadSpan p s (data p s).dcid (71+(data p s).s) (data p s).d :=
  ⟨sl.destination e.geometry,fun _ _ x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))⟩

end Quic.SendVN.RISCV64
