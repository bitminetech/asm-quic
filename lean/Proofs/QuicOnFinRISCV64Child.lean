import Proofs.QuicOnFinRISCV64Start
import Expected.QuicOnFinRISCV64Supply
noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem Ready.spEq (r : Ready p base s u) : stackPointer u = stack s := by
  have sp : u.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,sp]

theorem Ready.linkEq (r : Ready p base s u) : link u = offset base 66 := by
  simp [link,r.ra]

theorem Ready.low (r : Ready p base s t) : Quic.FinishedMac.RISCV64.bottom t = bottom s := by
  rw [Quic.FinishedMac.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem Ready.secretEq (r : Ready p base s t) : Quic.FinishedMac.RISCV64.secret t = secret s := by
  have h : t.regs.get? .x10 = some (secret s) := r.key
  simp [Quic.FinishedMac.RISCV64.secret,h]

theorem Ready.dstEq (r : Ready p base s t) : Quic.FinishedMac.RISCV64.dst t = slot s 14 := by
  have h : t.regs.get? .x11 = some (slot s 14) := r.output
  simp [Quic.FinishedMac.RISCV64.dst,h]

theorem Ready.tlsEq (r : Ready p base s t) : Quic.FinishedMac.RISCV64.tls t = tls s := by
  have h : t.regs.get? .x18 = some (tls s) := r.tlsPtr
  simp [Quic.FinishedMac.RISCV64.tls,h]

theorem Ready.args (r : Ready p base s t) :
    Quic.FinishedMac.RISCV64.pointers (macPC base) t =
    child (pointers base s) (slot s 14) (offset (bottom s) 1656) (offset (bottom s) 1712) := by
  rw [Quic.FinishedMac.RISCV64.pointers,r.tlsEq,r.secretEq,r.dstEq,r.low]
  rfl

theorem Ready.length (r : Ready p base s t) (e : Entry p base s perm) :
    Quic.FinishedMac.RISCV64.count p t = count p s := by
  rw [Quic.FinishedMac.RISCV64.count,count,r.tlsEq,BitVec.add_assoc]
  apply congrArg BitVec.toNat
  apply mapped_agrees
  intro j hj
  change (view p t).byteAt (offset (tls s) 720 + BitVec.ofNat 64 j) =
    (view p s).byteAt (offset (tls s) 720 + BitVec.ofNat 64 j)
  rw [addOffset]
  exact r.data _ (e.buffers.tls.away (by omega : 720+j < 8168))

theorem outputSpace (e : Entry p base s perm) : Quic.ExpandLabel.Span (bottom s) 1920 (slot s 14) 32 := by
  have := e.lower
  have loc : (slot s 14).toNat = (stack s).toNat + 112 := (floor e).index (by decide : 112 < 192)
  rw [stackNat e] at loc
  refine ⟨by omega,?_⟩
  intro a ha
  rw [within,bottomNat e]
  unfold within at ha
  omega

theorem outputIn (e : Entry p base s perm) (a : Address) (ha : within (slot s 14) 32 a) :
    within (bottom s) 2112 a := by
  apply narrow e
  have loc : (slot s 14).toNat = (stack s).toNat + 112 := (floor e).index (by decide : 112 < 192)
  unfold within at *
  omega

theorem Ready.subset (r : Ready p base s t) :
    ∀ i, Quic.FinishedMac.RISCV64.writes p t i → writes p s i := by
  intro i
  rw [Quic.FinishedMac.RISCV64.writes,r.low,r.dstEq,r.tlsEq]
  rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩|dg)
  · exact .inl ⟨j,by omega,eq⟩
  · refine .inl ⟨1920+(112+j),by omega,?_⟩
    change (p.physical (atByte (bottom s) (1920+(112+j)))).toNat = _
    rw [← plus,stackAt,← plus]
    exact eq
  · exact .inr dg

theorem Ready.visible {rights : Native.Rights} (r : Ready p base s t) (q : Ready p base z w)
    (e : Entry p base s perm) (f : Entry p base z rights) (pub : Public p s z) :
    Quic.FinishedMac.RISCV64.Public p t w := by
  simp only [Quic.FinishedMac.RISCV64.Public,r.spEq,q.spEq,r.secretEq,q.secretEq,r.dstEq,q.dstEq,
    r.tlsEq,q.tlsEq,r.linkEq,q.linkEq,r.length e,q.length f,slot,stack,pub.1,pub.2.1,pub.2.2.1,
    pub.2.2.2.2.1,pub.2.2.2.2.2.2,and_self]

theorem Ready.entry (r : Ready p base s t) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.FinishedMac.RISCV64.Entry p (macPC base) t perm ∧
    Quic.FinishedMac.RISCV64.Grants p (macPC base) t perm := by
  obtain ⟨b,resources⟩ := g.mac t r.frame r.spEq r.args r.data
  have loc : (macPC base).toNat = base.toNat - 9600 := by
    have := e.before
    rw [macPC,BitVec.toNat_sub];simp;omega
  have := e.before
  have := e.aligned
  have := e.extent
  have := e.lower
  have := e.spAligned
  refine ⟨⟨r.pc,by omega,by omega,by omega,b.loaded,b.code,r.init,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,b.shaAlign,
    b.shaEnd,b.shaLoaded,b.shaSep,b.routines,b.lease,b.stackRead,b.stackWrite,b.outputWrite,
    b.imageRead,b.textExecute,b.imageReadOnly⟩,resources⟩
  · rw [r.spEq];exact r.sp
  · rw [r.secretEq];exact r.key
  · rw [r.dstEq];exact r.output
  · rw [r.tlsEq];exact r.tlsPtr
  · rw [r.spEq,stackNat e];omega
  · rw [r.spEq,stackNat e];omega
  · rw [r.linkEq,offset,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · rw [r.low,r.args]
    apply e.buffers.narrow (by decide) (outputSpace e) (outputIn e)
    all_goals
      intro a ha
      change within (atByte (bottom s) _) 32 a at ha
      rw [within,(total e).index (by decide)] at ha
      unfold within
      omega
  · refine (Quic.ExpandLabel.collect_eq ?_).trans e.literal
    intro i hi
    exact r.data _ (e.buffers.literal.away hi)
  · rw [r.length e];exact e.length
  · rw [r.tlsEq];exact e.tlsAligned
  · rw [r.dstEq];exact slotAligned e (by decide)
  · exact fun a c ha => e.unique a c (r.subset _ ha)

#print axioms Ready.entry


end Quic.OnFin.RISCV64
