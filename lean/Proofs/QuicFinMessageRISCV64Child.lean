import Proofs.QuicFinMessageRISCV64Start
import Expected.QuicFinMessageRISCV64Supply
noncomputable section
namespace Quic.FinMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem Ready.spEq (r : Ready p base s u) : stackPointer u = stack s := by
  have sp : u.regs.get? .x2 = some (stack s) := r.held.sp
  simp [stackPointer,sp]

theorem Ready.linkEq (r : Ready p base s u) : link u = offset base 62 := by
  simp [link,r.ra]

theorem Ready.low (r : Ready p base s t) : Quic.FinishedMac.RISCV64.bottom t = bottom s := by
  rw [Quic.FinishedMac.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem Ready.secretEq (r : Ready p base s t) : Quic.FinishedMac.RISCV64.secret t = secret s := by
  have h : t.regs.get? .x10 = some (secret s) := r.key
  simp [Quic.FinishedMac.RISCV64.secret,h]

theorem Ready.dstEq (r : Ready p base s t) : Quic.FinishedMac.RISCV64.dst t = dst s+4 := by
  have h : t.regs.get? .x11 = some (dst s+4) := r.output
  simp [Quic.FinishedMac.RISCV64.dst,h]

theorem Ready.tlsEq (r : Ready p base s t) : Quic.FinishedMac.RISCV64.tls t = tls s := by
  have h : t.regs.get? .x18 = some (tls s) := r.held.tlsPtr
  simp [Quic.FinishedMac.RISCV64.tls,h]

theorem Ready.args (r : Ready p base s t) :
    Quic.FinishedMac.RISCV64.pointers (macPC base) t =
    child (pointers base s) (offset (bottom s) 1656) (offset (bottom s) 1712) := by
  rw [Quic.FinishedMac.RISCV64.pointers,r.tlsEq,r.secretEq,r.dstEq,r.low]
  rfl

theorem Ready.data (r : Ready p base s t) :
    Before (bottom s) 2032 (pointers base s) (view p s).byteAt (view p t).byteAt :=
  ⟨r.held.bytes,r.held.same⟩

theorem Ready.length (r : Ready p base s t) (e : Entry p base s perm) :
    Quic.FinishedMac.RISCV64.count p t = count p s := by
  rw [Quic.FinishedMac.RISCV64.count,count,r.tlsEq,BitVec.add_assoc]
  apply congrArg BitVec.toNat
  apply mapped_agrees
  intro j hj
  change (view p t).byteAt (offset (tls s) 720 + BitVec.ofNat 64 j) =
    (view p s).byteAt (offset (tls s) 720 + BitVec.ofNat 64 j)
  rw [addOffset]
  apply r.held.same _ (e.buffers.tls.away (by omega : 720+j < 8168))
  intro h
  apply e.buffers.separate _ ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 4 ≤ 36) _)⟩
  exact inside e.buffers.tls.bound (by omega)

theorem Ready.subset (r : Ready p base s t) :
    ∀ i, Quic.FinishedMac.RISCV64.writes p t i → writes p s i := by
  intro i
  rw [Quic.FinishedMac.RISCV64.writes,r.low,r.dstEq,r.tlsEq]
  rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩|dg)
  · exact .inl ⟨j,by omega,eq⟩
  · refine .inr (.inl ⟨4+j,by omega,?_⟩)
    change (p.physical (offset (dst s) (4+j))).toNat = _
    rw [← addOffset]
    exact eq
  · exact .inr (.inr dg)

theorem Ready.visible {rights : Native.Rights} (r : Ready p base s t) (q : Ready p base z w)
    (e : Entry p base s perm) (f : Entry p base z rights) (pub : Public p s z) :
    Quic.FinishedMac.RISCV64.Public p t w := by
  simp only [Quic.FinishedMac.RISCV64.Public,r.spEq,q.spEq,r.secretEq,q.secretEq,r.dstEq,q.dstEq,
    r.tlsEq,q.tlsEq,r.linkEq,q.linkEq,r.length e,q.length f,stack,pub.1,pub.2.1,pub.2.2.1,
    pub.2.2.2.1,pub.2.2.2.2.2,and_self]

theorem Ready.entry (r : Ready p base s t) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.FinishedMac.RISCV64.Entry p (macPC base) t perm ∧
    Quic.FinishedMac.RISCV64.Grants p (macPC base) t perm := by
  obtain ⟨b,resources⟩ := g.mac t r.frame r.spEq r.args r.data
  have loc : (macPC base).toNat = base.toNat - 2848 := by
    have := e.before
    rw [macPC,BitVec.toNat_sub];simp;omega
  have := e.before
  have := e.aligned
  have := e.extent
  have := e.lower
  have := e.spAligned
  refine ⟨⟨r.pc,by omega,by omega,by omega,b.loaded,b.code,r.held.init,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,b.shaAlign,
    b.shaEnd,b.shaLoaded,b.shaSep,b.routines,b.lease,b.stackRead,b.stackWrite,b.outputWrite,
    b.imageRead,b.textExecute,b.imageReadOnly⟩,resources⟩
  · rw [r.spEq];exact r.held.sp
  · rw [r.secretEq];exact r.key
  · rw [r.dstEq];exact r.output
  · rw [r.tlsEq];exact r.held.tlsPtr
  · rw [r.spEq,stackNat e];omega
  · rw [r.spEq,stackNat e];omega
  · rw [r.linkEq,offset,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · rw [r.low,r.args]
    apply e.buffers.narrow (by decide)
    all_goals
      intro a ha
      change within (atByte (bottom s) _) 32 a at ha
      rw [within,(total e).index (by decide)] at ha
      unfold within
      omega
  · refine (Quic.ExpandLabel.collect_eq ?_).trans e.literal
    intro i hi
    apply r.data.frame _ (e.buffers.literal.away hi)
    intro ha
    exact e.buffers.label _ ⟨ha.1,by have := ha.2;omega⟩ (inside e.buffers.literal.bound hi)
  · rw [r.length e];exact e.length
  · rw [r.tlsEq];exact e.tlsAligned
  · rw [r.dstEq];exact e.dstAligned
  · exact fun a c ha => e.unique a c (r.subset _ ha)

#print axioms Ready.entry


end Quic.FinMessage.RISCV64
