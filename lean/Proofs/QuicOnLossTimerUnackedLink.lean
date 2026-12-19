import Proofs.QuicOnLossTimerBinding
import Proofs.QuicOnLossTimerSaving
import Expected.QuicCryptoUnackedLinked
import Proofs.QuicOnLossTimerSentAgreement
import Proofs.QuicStreamFreeSaved

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000



open CryptoUnacked (callerBytes linkedSite stackRegion Public publicKey)

def unackedBlock (pr : Profile) : Address × List UInt8 :=
  ((linkedSite pr).call,callerBytes pr)

theorem unackedFacts (pr : Profile) :
    (callSite pr 8).kind = .unacked ∧
    (callSite pr 8).entry = (linkedSite pr).entry ∧
    (callSite pr 8).edge.site = (linkedSite pr).call ∧
    partOf pr (unackedBlock pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

def callerRegion (l : Load pr) : Region := ⟨l.actualCall,(callerBytes pr).length⟩

theorem Bound.unacked (b : Bound l d p) : (d 8).actualEntry = p.child .unacked := by
  rw [← b.located.child,(unackedFacts pr).1]

theorem Bound.afterCall (b : Bound l d p) :
    CryptoUnacked.returnPC (d 8) = p.resume pr 8 :=
  resume b.links b.located b.entry _

theorem Bound.unacked_link (h : Bound l d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    CryptoUnacked.Linked pr (d 8) read ∧ (callerRegion (d 8)).Valid ∧
    (p.stack pr).Disjoint (callerRegion (d 8)) := by
  obtain ⟨_,entry,site,fit⟩ := unackedFacts pr
  obtain ⟨valid,_,st,bytes⟩ := h.covered g 8 im _ fit
  have pc : (d 8).actualCall = (unackedBlock pr).1 + (d 8).slide := by
    rw [(d _).callIdentity,(h.links 8).2.1,site];rfl
  refine ⟨⟨(h.links 8).1.trans entry,(h.links 8).2.1.trans site,?_⟩,?_,?_⟩
  · intro i hi
    rw [getElem!_pos (callerBytes pr) i hi,CryptoUnacked.address,pc]
    exact bytes i hi
  · rw [callerRegion,pc];exact valid
  · rw [callerRegion,pc];exact st

def ukey (pr : Profile) (p : Buffers) (l : Load pr) (r : SentRing) (q : SetLossTimer.Space) :=
  publicKey l (p.childSP pr) (r.layout p pr q) r.slots

variable {q : SetLossTimer.Space} {r : SentRing}

theorem Geometry.unackedStack (g : Geometry pr p) (l : Load pr) (r : SentRing)
    (q : SetLossTimer.Space) :
    let st := stackRegion pr (ukey pr p l r q)
    inside (p.scratch pr) st.base st.size ∧ st.base.toNat + st.size ≤ (p.fp pr).toNat := by
  have enough : 2 * pr.stack ≤ borrowed pr := by cases pr <;> decide +kernel
  have below := g.below
  unfold writable at below
  have child := g.child_nat
  have fp := g.fp_nat
  have start := g.stack_nat
  unfold writable at start
  by_cases x : pr = .linuxX86 ∨ pr = .macosX86 ∨ pr = .windowsX86
  · have size : pr.stack = 8 := by rcases x with h|h|h <;> rw [h] <;> rfl
    simp only [stackRegion,if_pos x,ukey,publicKey,inside,Buffers.scratch,writable]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 8 ≤ _;omega)]
    simp only [show (8 : Address).toNat = 8 from rfl]
    omega
  · have size : pr.stack = 0 := by cases pr <;> first | rfl | exact absurd (by decide) x
    simp only [stackRegion,if_neg x,ukey,publicKey,inside,Buffers.scratch,writable]
    omega

end Quic.OnLossTimer.Registered
